/-
  A successful `Execute`, `Stage` or `Approve` asked the pinned Falcon verifier to check a signature over SHA-256 of
  the exact signed message, against the key stored in the account, and the verifier said yes.
-/
import FalconGuardLean.Proofs.Checks
import FalconGuardLean.Proofs.Digest
import FalconGuardLean.Proofs.Verify

open LeanSVM LeanSVM.Verify FalconGuardLean.Guard

namespace FalconGuardLean.Proofs

/-- `n` bytes of a raw memory map from `a`. -/
def memBytes (m : UInt64 → UInt8) (a : UInt64) : Nat → List UInt8
  | 0 => []
  | k + 1 => m a :: memBytes m (a + 1) k

/-- The 32-byte key at `p` in a raw memory map. -/
def memPubkey (m : UInt64 → UInt8) (p : UInt64) : Pubkey :=
  ⟨memReadU64 m p, memReadU64 m (p + 8), memReadU64 m (p + 16), memReadU64 m (p + 24)⟩

theorem readBytes_eq_memBytes (s : SvmState) (a : UInt64) (n : Nat) : s.readBytes a n = memBytes s.mem a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [SvmState.readBytes, memBytes, ih]; rfl

theorem memBytes_of_copy {m : UInt64 → UInt8} {t : SvmState} {a b : UInt64} {n : Nat}
    (h : ∀ k : Nat, k < n → m (a + k.toUInt64) = t.mem (b + k.toUInt64)) : memBytes m a n = t.readBytes b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (by omega)
    simp only [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero] at h0
    simp only [memBytes, SvmState.readBytes, SvmState.readU8, h0]
    congr 1
    apply ih; intro k hk
    have := h (k + 1) (by omega)
    rwa [show (k + 1).toUInt64 = k.toUInt64 + 1 from UInt64.ofNat_add k 1, UInt64.add_comm k.toUInt64 1,
      ← UInt64.add_assoc, ← UInt64.add_assoc] at this

theorem getClock_frame {p : UInt64} {s s' : SvmState} (h : getClock p s = .ok 0 s') (hp : p.toNat + 40 < 2 ^ 64) :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, (x.toNat < p.toNat ∨ p.toNat + 40 ≤ x.toNat) → s'.mem x = s.mem x := by
  unfold getClock sysGetClock at h
  by_cases h0 : p = 0
  · subst h0; simp at h
  · have hb : (p == 0) = false := beq_false_of_ne h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    cases h
    refine ⟨rfl, rfl, fun x hx => ?_⟩
    have e : ∀ c : UInt64, c.toNat ≤ 32 → (p + c).toNat = p.toNat + c.toNat := fun c hc =>
      u64_add_toNat_noWrap (by omega)
    have e8 := e 8 (by decide); have e16 := e 16 (by decide); have e24 := e 24 (by decide)
    have e32 := e 32 (by decide)
    simp only [UInt64.reduceToNat] at e8 e16 e24 e32
    rw [mem_write_out (by omega) (by omega), mem_write_out (by omega) (by omega), mem_write_out (by omega) (by omega),
      mem_write_out (by omega) (by omega), mem_write_out (by omega) (by omega)]

theorem message_congr {lo out : UInt64} {s t : SvmState}
    {progId authority target dataPtr flagsPtr payloadPtr payloadLen views count : UInt64}
    (hst : SameAbove lo s t) (hI : DigestInputs s lo out progId authority target dataPtr flagsPtr payloadPtr payloadLen
      views count) :
    message t progId authority target dataPtr flagsPtr payloadPtr payloadLen views count
      = message s progId authority target dataPtr flagsPtr payloadPtr payloadLen views count := by
  obtain ⟨-, hc, hProg, hAuth, hData, hTarget, hFlags, hPay, -, hViews, hKeys⟩ := hI
  have hd8 : (dataPtr + 8).toNat = dataPtr.toNat + 8 :=
    u64_add_toNat_noWrap (by have := hData.2; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hfp : flagsPtr.toNat = (flagsPtr - 1).toNat + 1 := by
    have e : flagsPtr = (flagsPtr - 1) + 1 := by simp
    conv => lhs; rw [e]
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
    exact Nat.mod_eq_of_lt (by have := hFlags.2; omega)
  have hacc : accountsBytes t (fun j => AccountView.keyPtr (t.readU64 (views + (2 + j) * 8))) flagsPtr 0 count.toNat
      = accountsBytes s (fun j => AccountView.keyPtr (s.readU64 (views + (2 + j) * 8))) flagsPtr 0 count.toNat := by
    apply accountsBytes_congr
    intro i hi
    have hi64 : (0 + i.toUInt64).toNat = i := by
      rw [UInt64.zero_add, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hlt : 0 + i.toUInt64 < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    refine ⟨?_, readBytes_of_sameAbove hst ?_⟩
    · rw [readU64_of_sameAbove hst (hViews _ hlt)]; exact readBytes_of_sameAbove hst (hKeys _ hlt)
    · have e : (flagsPtr + (0 + i.toUInt64)).toNat = (flagsPtr - 1).toNat + 1 + i := by
        rw [UInt64.toNat_add, hi64, hfp]; exact Nat.mod_eq_of_lt (by have := hFlags.2; omega)
      exact ⟨by have := hFlags.1; omega, by have := hFlags.2; omega⟩
  simp only [message, hacc, readBytes_of_sameAbove hst hProg, readBytes_of_sameAbove hst hAuth,
    readBytes_of_sameAbove hst hTarget, readBytes_of_sameAbove hst hPay,
    readBytes_of_sameAbove hst (show Above lo (flagsPtr - 1) 1 from ⟨hFlags.1, by have := hFlags.2; omega⟩),
    readBytes_of_sameAbove hst (show Above lo dataPtr 8 from ⟨hData.1, by have := hData.2; omega⟩),
    readBytes_of_sameAbove hst (show Above lo (dataPtr + 8) 8 from
      ⟨by have := hData.1; omega, by have := hData.2; omega⟩)]

theorem above_weaken {lo lo' p : UInt64} {n : Nat} (h : Above lo p n) (hl : lo'.toNat ≤ lo.toNat) : Above lo' p n :=
  ⟨by have := h.1; omega, h.2⟩

/-- Where the runtime puts what `executeOne` reads, relative to the stack pointer `s.stackSp` when it starts: the
    program id, instruction data, account keys and account data lie in the serialized input above the stack, and the
    account views lie in the entrypoint's stack frame above the current stack pointer. -/
structure ExecuteLayout (s : SvmState) (views n : UInt64) (data : LeanSVM.ByteSlice) (progId : Ptr) (m : UInt64) :
    Prop where
  room : 2088 ≤ s.stackSp.toNat
  progAbove : Above s.stackSp progId 32
  dataAbove : Above s.stackSp data.ptr data.len.toNat
  viewsAbove : ∀ j : UInt64, j < n → Above s.stackSp (views + j * 8) 8
  keysAbove : ∀ j : UInt64, j < n → Above s.stackSp (AccountView.keyPtr (s.readU64 (views + j * 8))) 32
  storedKeyAbove : Above s.stackSp (AccountView.dataPtr (s.readU64 views) + (PREPARED_OFFSET + PREPARED_LEN * m)) 1024

theorem digestInputs_of_layout {s t : SvmState} {views n m lo out : UInt64} {data : LeanSVM.ByteSlice} {progId : Ptr}
    (hL : ExecuteLayout s views n data progId m) (hst : SameAbove s.stackSp s t) (hlo : lo.toNat ≤ s.stackSp.toNat)
    (hlo1 : 1200 ≤ lo.toNat)
    (hout : Above lo out 32) (hn : 3 ≤ n.toNat) (hc : (n - 3).toNat ≤ 32)
    (hlen : 16 + 666 + 1 + (n - 3).toNat < data.len.toNat) :
    DigestInputs t lo out progId (s.readU64 views) (s.readU64 (views + 8)) data.ptr (data.ptr + (16 + SIG_LEN) + 1)
      (data.ptr + (16 + SIG_LEN) + 1 + (n - 3)) (data.len - (16 + SIG_LEN + 1 + (n - 3))) views (n - 3) := by
  obtain ⟨hroom, hProg, hData, hViews, hKeys, -⟩ := hL
  have hd1 := hData.1; have hd2 := hData.2
  have hn3 : (n - 3).toNat = n.toNat - 3 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hn))]; rfl
  have hS : (16 + SIG_LEN + 1 : UInt64).toNat = 683 := rfl
  have hF : (data.ptr + (16 + SIG_LEN) + 1).toNat = data.ptr.toNat + 683 := by
    rw [UInt64.add_assoc, u64_add_toNat_noWrap (by rw [hS]; omega), hS]
  have hFm : (data.ptr + (16 + SIG_LEN) + 1 - 1).toNat = data.ptr.toNat + 682 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hF]; simp)), hF,
      show (1 : UInt64).toNat = 1 from rfl]; omega
  have hP : (data.ptr + (16 + SIG_LEN) + 1 + (n - 3)).toNat = data.ptr.toNat + 683 + (n - 3).toNat := by
    rw [u64_add_toNat_noWrap (by rw [hF]; omega), hF]
  have hPl : (data.len - (16 + SIG_LEN + 1 + (n - 3))).toNat = data.len.toNat - 683 - (n - 3).toNat := by
    have e : (16 + SIG_LEN + 1 + (n - 3)).toNat = 683 + (n - 3).toNat := by
      rw [u64_add_toNat_noWrap (by rw [hS]; omega), hS]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e]; omega)), e]; omega
  have hlt : ∀ j : UInt64, j < n - 3 → 2 + j < n := fun j hj => by
    have := UInt64.lt_iff_toNat_lt.mp hj
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [u64_add_toNat_noWrap (by have : (2 : UInt64).toNat = 2 := rfl; omega)]
    have : (2 : UInt64).toNat = 2 := rfl; omega
  have k0 := hKeys 0 (UInt64.lt_iff_toNat_lt.mpr (by simp; omega))
  have k1 := hKeys 1 (UInt64.lt_iff_toNat_lt.mpr (by simp; omega))
  simp only [UInt64.zero_mul, UInt64.add_zero, UInt64.one_mul] at k0 k1
  refine ⟨by omega, hc, above_weaken hProg hlo, above_weaken k0 hlo, above_weaken ⟨hd1, by omega⟩ hlo,
    above_weaken k1 hlo, ⟨by rw [hFm]; omega, by rw [hFm]; omega⟩, ⟨by rw [hP]; omega, by rw [hP, hPl]; omega⟩,
    hout, fun j hj => above_weaken (hViews _ (hlt j hj)) hlo, fun j hj => ?_⟩
  rw [readU64_of_sameAbove hst (hViews _ (hlt j hj))]
  exact above_weaken (hKeys _ (hlt j hj)) hlo

theorem u32_roundtrip (x : UInt64) (h : x.toNat < 2 ^ 32) : x.toUInt32.toUInt64 = x := by
  apply UInt64.toNat_inj.mp; simp; omega

theorem memPubkey_of_agree {m : UInt64 → UInt8} {s : SvmState} {p : UInt64}
    (h : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → m x = s.mem x) (hw : p.toNat + 32 < 2 ^ 64) :
    memPubkey m p = readPubkey s p := by
  have key : ∀ c : UInt64, c.toNat ≤ 24 → memReadU64 m (p + c) = s.readU64 (p + c) := by
    intro c hc
    have e : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    show ({ s with mem := m } : SvmState).readU64 (p + c) = _
    exact readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; exact h x (by omega) (by omega)
  have k0 := key 0 (by decide)
  simp only [UInt64.add_zero] at k0
  simp only [memPubkey, readPubkey, k0, key 8 (by decide), key 16 (by decide), key 24 (by decide)]

/-- The Falcon verifier program (`verifier/`, or the Rust one in `reference/`), as the guard relies on it: whenever the program at
    `VERIFIER` returns success for a `Verify` instruction (tag 0, then a `u32` offset, a 32-byte digest and a 666-byte
    signature) whose only account is `info`, `Accepts` holds of the 1,024-byte prepared key at that offset in the
    account's data, the digest and the signature. With `Accepts` Falcon-512 verification, this is the one fact about
    the outside world the signature theorem assumes. -/
def VerifierSound (Accepts : List UInt8 → List UInt8 → List UInt8 → Prop)
    (handler : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)) : Prop :=
  ∀ (mem : UInt64 → UInt8) (inv : CpiInvocation) (info : CpiAccountInfo),
    memPubkey mem inv.progKeyPtr = VERIFIER → (handler mem inv).1 = 0 → inv.dataLen = 703 → mem inv.dataPtr = 0 →
    inv.infos = [info] →
    Accepts (memBytes mem (info.dataPtr + (memReadU32 mem (inv.dataPtr + 1)).toUInt64) 1024)
      (memBytes mem (inv.dataPtr + 5) 32) (memBytes mem (inv.dataPtr + 37) 666)

/-- A successful `executeOne` called the program at `VERIFIER`, and it returned success, on a `Verify` instruction
    whose account is the authority, at the offset of member `m`'s stored key, with SHA-256 of `message` (over memory as
    it was) as the digest and the instruction's signature bytes. -/
theorem executeOne_verified {views n : UInt64} {data : LeanSVM.ByteSlice} {progId : Ptr} {sa m : UInt64}
    {s s' : SvmState} (hL : ExecuteLayout s views n data progId m) (hm : m.toNat < 3)
    (h : executeOne views n data progId sa m s = .ok () s') :
    ∃ (mem : UInt64 → UInt8) (inv : CpiInvocation) (info : CpiAccountInfo),
      (s.cpiHandler mem inv).1 = 0 ∧ memPubkey mem inv.progKeyPtr = VERIFIER ∧
      inv.dataLen = 703 ∧ mem inv.dataPtr = 0 ∧
      (memReadU32 mem (inv.dataPtr + 1)).toUInt64 = PREPARED_OFFSET + PREPARED_LEN * m ∧
      inv.infos = [info] ∧ info.keyPtr = AccountView.keyPtr (s.readU64 views) ∧
      memBytes mem (info.dataPtr + (PREPARED_OFFSET + PREPARED_LEN * m)) 1024 =
        s.readBytes (AccountView.dataPtr (s.readU64 views) + (PREPARED_OFFSET + PREPARED_LEN * m)) 1024 ∧
      memBytes mem (inv.dataPtr + 5) 32 = Sha256.hash (message s progId (s.readU64 views) (s.readU64 (views + 8))
        data.ptr (data.ptr + (16 + SIG_LEN) + 1) (data.ptr + (16 + SIG_LEN) + 1 + (n - 3))
        (data.len - (16 + SIG_LEN + 1 + (n - 3))) views (n - 3)) ∧
      memBytes mem (inv.dataPtr + 37) 666 = s.readBytes (data.ptr + 16) 666 := by
  have hroom := hL.room
  have hchk := executeOne_checked (by omega) h
  unfold executeOne at h
  simp only [bind_ok_iff, require_ok_iff, stackAlloc_ok_iff, loadU64_ok_iff, loadU8_ok_iff, pubkeyEq_ok_iff,
    viewAt, isWritable_ok_iff, isSigner_ok_iff, isExecutable_ok_iff, keyIs_ok_iff, isPercolator, isLimitMatcher,
    isToken, isToken2022, isSystem, isLoader, isVerifier, rawLoadU64_ok_iff, rawLoadU8_ok_iff,
    AccountView.dataLen, AccountView.readDataU8, AccountView.readDataU64,
    and_assoc, exists_and_left, exists_eq_left, exists_const] at h
  simp only [readU8_stackSp, readU64_stackSp, readPubkey_stackSp, beq_iff_eq, decide_eq_true_eq, UInt64.reduceMul,
    UInt64.reduceAdd, UInt64.reduceAnd, UInt64.add_zero, UInt64.zero_mul] at h
  obtain ⟨hN, -, -, -, -, hCount, -, -, -, a, s1, hClock, rfl, -, -, prot, s2, hProt, -, -, _, s3, hCheck, _, s4,
    hDig, _, s5, hVer, -⟩ := h
  have e2 := requiresQuorum_pure _ _ s1 prot s2 hProt; subst s2
  have e3 := checkInstruction_pure _ _ _ _ _ _ _ _ _ s1 _ s3 hCheck; subst s3
  have hspl := s.stackSp.toNat_lt
  have h72 : (s.stackSp - 72).toNat = s.stackSp.toNat - 72 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have : (72 : UInt64).toNat = 72 := rfl; omega))]
    rfl
  have hout : (s.stackSp - 72 + 40).toNat = s.stackSp.toNat - 32 := by
    rw [u64_add_toNat_noWrap (by rw [h72]; have : (40 : UInt64).toNat = 40 := rfl; omega), h72]
    have : (40 : UInt64).toNat = 40 := rfl; omega
  -- The clock read writes 40 bytes below the stack pointer.
  obtain ⟨hCsp, hCcpi, hCf⟩ := getClock_frame hClock (by rw [h72]; omega)
  have hS1 : SameAbove s.stackSp s s1 := fun x hx => by
    rw [hCf x (by right; rw [h72]; omega)]; try rfl
  -- What the account count check gave.
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCount
  obtain ⟨⟨-, hc2⟩, hc3⟩ := hCount
  have hn3 : 3 ≤ n.toNat := UInt64.le_iff_toNat_le.mp hN
  have hc : (n - 3).toNat ≤ 32 := UInt64.le_iff_toNat_le.mp hc2
  have hS : (16 + SIG_LEN + 1 : UInt64).toNat = 683 := rfl
  have hlen : 16 + 666 + 1 + (n - 3).toNat < data.len.toNat := by
    have e : (16 + SIG_LEN + 1 + (n - 3)).toNat = 683 + (n - 3).toNat := by
      rw [u64_add_toNat_noWrap (by rw [hS]; omega), hS]
    have := UInt64.lt_iff_toNat_lt.mp hc3; omega
  -- The digest.
  have hDI : DigestInputs s1 s1.stackSp (s.stackSp - 72 + 40) progId (s.readU64 views) (s.readU64 (views + 8))
      data.ptr (data.ptr + (16 + SIG_LEN) + 1) (data.ptr + (16 + SIG_LEN) + 1 + (n - 3))
      (data.len - (16 + SIG_LEN + 1 + (n - 3))) views (n - 3) := by
    rw [hCsp]
    exact digestInputs_of_layout hL hS1 (by show (s.stackSp - 72).toNat ≤ _; omega)
      (by show 1200 ≤ (s.stackSp - 72).toNat; omega)
      ⟨by show (s.stackSp - 72).toNat ≤ _; omega, by omega⟩ hn3 hc hlen
  obtain ⟨hHash, hDcpi, hDsp, hDf⟩ := digest_ok hDI hDig
  have hS4 : SameAbove s.stackSp s s4 := fun x hx => by
    rw [hDf x (by rw [hCsp]; show (s.stackSp - 72).toNat ≤ _; omega) (by unfold inSpanNat; omega), hS1 x hx]
  have hsIn : DigestInputs s s.stackSp progId progId (s.readU64 views) (s.readU64 (views + 8))
      data.ptr (data.ptr + (16 + SIG_LEN) + 1) (data.ptr + (16 + SIG_LEN) + 1 + (n - 3))
      (data.len - (16 + SIG_LEN + 1 + (n - 3))) views (n - 3) :=
    digestInputs_of_layout hL (fun _ _ => rfl) (Nat.le_refl _) (by omega) hL.progAbove hn3 hc hlen
  -- The verifier call.
  have h4sp : s4.stackSp.toNat = s.stackSp.toNat - 1272 := by
    rw [hDsp, hCsp]; show (s.stackSp - 72 - 1200).toNat = _
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h72]; have : (1200 : UInt64).toNat = 1200 := rfl; omega)), h72]
    have : (1200 : UInt64).toNat = 1200 := rfl; omega
  have hd1 := hL.dataAbove.1; have hd2 := hL.dataAbove.2
  have hsig : (data.ptr + 16).toNat = data.ptr.toNat + 16 :=
    u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)
  obtain ⟨mem, hH, hMf, hPK, -, -, -, -, -, hDP, hDL, ⟨info, hInf, hIK, hID⟩, hTag, hOff, hDigB, hSigB⟩ :=
    verifyCpi_ok (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩) hVer
  have hB : (s4.stackSp - 816).toNat = s.stackSp.toNat - 2088 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have : (816 : UInt64).toNat = 816 := rfl; omega)), h4sp]
    have : (816 : UInt64).toNat = 816 := rfl; omega
  -- Memory the verifier saw, at or above the stack pointer, is the memory `executeOne` started with.
  have hsee : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → mem x = s.mem x := fun x hx => by
    rw [hMf x (by unfold inSpanNat; omega), hS4 x hx]
  have hcpi : s4.cpiHandler = s.cpiHandler := by rw [hDcpi, hCcpi]
  refine ⟨mem, _, info, hcpi ▸ hH, ?_, hDL, ?_, ?_, hInf, hIK, ?_, ?_, ?_⟩
  · show memPubkey mem (memReadU64 mem (s4.stackSp - 816)) = _
    rw [hPK]
    have hk := hL.keysAbove (n - 1) (UInt64.lt_iff_toNat_lt.mpr (by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega))
    rw [memPubkey_of_agree (s := s) (fun x h1 _ => hsee x (by have := hk.1; omega)) hk.2]
    exact hchk.verifier
  · show mem (memReadU64 mem (s4.stackSp - 816 + 24)) = 0
    rw [hDP]; exact hTag
  · show (memReadU32 mem (memReadU64 mem (s4.stackSp - 816 + 24) + 1)).toUInt64 = _
    have hoff : (PREPARED_OFFSET + PREPARED_LEN * m).toNat = 74 + 1024 * m.toNat := by
      show (74 + 1024 * m).toNat = _
      rw [u64_add_toNat_noWrap, UInt64.toNat_mul] <;> simp <;> omega
    rw [hDP, UInt64.add_assoc, show (112 : UInt64) + 1 = 113 from rfl, hOff, u32_roundtrip _ (by omega)]
  · rw [hID]
    have hk := hL.storedKeyAbove
    apply memBytes_of_copy
    intro k hk'
    have e : (AccountView.dataPtr (s.readU64 views) + (PREPARED_OFFSET + PREPARED_LEN * m) + k.toUInt64).toNat
        = (AccountView.dataPtr (s.readU64 views) + (PREPARED_OFFSET + PREPARED_LEN * m)).toNat + k := by
      rw [u64_add_toNat_noWrap (by rw [UInt64.toNat_ofNat']; have := hk.2; rw [Nat.mod_eq_of_lt (by omega)]; omega),
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hsee _ (by have := hk.1; omega)
  · show memBytes mem (memReadU64 mem (s4.stackSp - 816 + 24) + 5) 32 = _
    rw [hDP, UInt64.add_assoc, show (112 : UInt64) + 5 = 117 from rfl]
    rw [memBytes_of_copy (t := s4) (b := s.stackSp - 72 + 40) fun k hk => by
      have := hDigB k.toUInt64 (UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; simpa using hk))
      exact this]
    rw [hHash, message_congr hS1 hsIn]
  · show memBytes mem (memReadU64 mem (s4.stackSp - 816 + 24) + 37) 666 = _
    rw [hDP, UInt64.add_assoc, show (112 : UInt64) + 37 = 149 from rfl]
    rw [memBytes_of_copy (t := s4) (b := data.ptr + 16) fun k hk => by
      have := hSigB k.toUInt64 (UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; simpa using hk))
      exact this]
    exact readBytes_of_sameAbove hS4 ⟨by omega, by omega⟩


/-- **The signature theorem.** If the verifier program is sound (`VerifierSound`), a successful `Execute`, `Stage` or
    `Approve` carried a signature that `Accepts` with member `m`'s key as stored in the authority account, over
    SHA-256 of exactly `message`: the guard, authority, nonce, expiry, target, every account and flag, and the payload,
    as they were in memory when the instruction ran. -/
theorem executeOne_signed {Accepts : List UInt8 → List UInt8 → List UInt8 → Prop} {views n : UInt64}
    {data : LeanSVM.ByteSlice} {progId : Ptr} {sa m : UInt64} {s s' : SvmState}
    (hV : VerifierSound Accepts s.cpiHandler) (hL : ExecuteLayout s views n data progId m) (hm : m.toNat < 3)
    (h : executeOne views n data progId sa m s = .ok () s') :
    Accepts (s.readBytes (AccountView.dataPtr (s.readU64 views) + (PREPARED_OFFSET + PREPARED_LEN * m)) 1024)
      (Sha256.hash (message s progId (s.readU64 views) (s.readU64 (views + 8)) data.ptr (data.ptr + (16 + SIG_LEN) + 1)
        (data.ptr + (16 + SIG_LEN) + 1 + (n - 3)) (data.len - (16 + SIG_LEN + 1 + (n - 3))) views (n - 3)))
      (s.readBytes (data.ptr + 16) 666) := by
  obtain ⟨mem, inv, info, h0, hP, h703, hT, hOff, hI, -, hKey, hDig, hSig⟩ := executeOne_verified hL hm h
  have := hV mem inv info hP h0 h703 hT hI
  rwa [hOff, hKey, hDig, hSig] at this

end FalconGuardLean.Proofs
