/-
  The program the guard calls in `invokeTarget` cannot change the authority account's data: the guard passes the
  authority as a read-only signer, and the runtime lets a callee write only what it is given writable and owns.
-/
import FalconGuardLean.Proofs.Signature

open LeanSVM LeanSVM.Verify FalconGuardLean.Guard

namespace FalconGuardLean.Proofs

/-- `metaChecksLoop` from `i`: every account whose key is the authority's is flagged exactly as signer. -/
theorem metaChecksLoop_signer {views base authority target flagsPtr i count : UInt64} {s s' : SvmState}
    (h : metaChecksLoop views base authority target flagsPtr i count s = .ok () s') :
    ∀ j : UInt64, i ≤ j → j < count →
      readPubkey s (AccountView.keyPtr (s.readU64 (views + (base + j) * 8))) = readPubkey s (AccountView.keyPtr authority) →
      s.readU8 (flagsPtr + j) = SIGNER := by
  rw [metaChecksLoop] at h
  by_cases hi : i < count
  · simp only [hi, ↓reduceDIte, bind_ok_iff, viewAt, loadU64_ok_iff, loadU8_ok_iff, require_ok_iff, pubkeyEq_ok_iff,
      and_assoc, exists_and_left, exists_eq_left] at h
    obtain ⟨-, -, _, _, b, s1, hNE, rfl, _, hIf⟩ := h
    have e1 := noEarlierLoop_pure _ _ _ _ _ s true s1 hNE
    subst s1
    have hrec : metaChecksLoop views base authority target flagsPtr (i + 1) count s = .ok () s' := by
      repeat' (first | (split at hIf) | (simp only [bind_ok_iff, require_ok_iff, isWritable_ok_iff, isSigner_ok_iff,
        and_assoc, exists_and_left, exists_eq_left] at hIf))
      all_goals first | exact hIf | (obtain ⟨-, _, h'⟩ := hIf; exact h') | (obtain ⟨-, -, _, _, h'⟩ := hIf; exact h')
    intro j hij hjc hk
    by_cases hji : j = i
    · subst hji
      simp only [hk, decide_true, ↓reduceIte, bind_ok_iff, require_ok_iff] at hIf
      obtain ⟨_, _, ⟨hf, -⟩, -⟩ := hIf
      exact beq_iff_eq.mp hf
    · have hij' : i + 1 ≤ j := by
        have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hi
        have hi1 : (i + 1).toNat = i.toNat + 1 := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
        rw [UInt64.le_iff_toNat_le, hi1]
        have := UInt64.le_iff_toNat_le.mp hij
        have : j.toNat ≠ i.toNat := fun e => hji (UInt64.toNat_inj.mp e)
        omega
      exact metaChecksLoop_signer hrec j hij' hjc hk
  · intro j hij hjc; exact absurd (UInt64.lt_of_le_of_lt hij hjc) hi
termination_by (count.toNat - i.toNat)
decreasing_by exact loop_dec ‹_›

/-- A successful `checkInstruction`: every target account whose key is the authority's is flagged exactly as signer,
    so its writable bit is clear. -/
theorem checkInstruction_signer_only {views base authority target flagsPtr payloadPtr payloadLen count : UInt64}
    {progId : Ptr} {s s' : SvmState}
    (h : checkInstruction views base authority target flagsPtr payloadPtr payloadLen count progId s = .ok () s') :
    ∀ j : UInt64, j < count →
      readPubkey s (AccountView.keyPtr (s.readU64 (views + (base + j) * 8))) = readPubkey s (AccountView.keyPtr authority) →
      s.readU8 (flagsPtr + j) &&& WRITABLE = 0 := by
  unfold checkInstruction at h
  simp only [bind_ok_iff, require_ok_iff] at h
  obtain ⟨ai, s1, hA, b, s2, hB, _, s3, ⟨-, hs3⟩, hM⟩ := h
  have e1 := authorityIndexLoop_pure _ _ _ _ _ s ai s1 hA; subst s1
  have e2 := allowed_pure _ _ _ _ _ _ _ _ _ _ s b s2 hB; subst s2; subst s3
  intro j hj hk
  rw [metaChecksLoop_signer hM j (UInt64.zero_le) hj hk]
  rfl

/-- What `targetMetasLoop` writes for account `j`: its meta (key pointer, writable byte) and its account info. -/
structure TargetEntry (t : SvmState) (metas infos j : UInt64) (acc : AccountView) (flag : UInt8) (dlen : UInt64) :
    Prop where
  metaKey : t.readU64 (metas + 16 * j) = AccountView.keyPtr acc
  metaW : t.mem (metas + 16 * j + 8) = (if flag &&& WRITABLE != 0 then 1 else 0)
  infoKey : t.readU64 (infos + 56 * j) = AccountView.keyPtr acc
  infoLam : t.readU64 (infos + 56 * j + 8) = acc + ABI.accLamportsOffset
  infoLen : t.readU64 (infos + 56 * j + 16) = dlen
  infoData : t.readU64 (infos + 56 * j + 24) = AccountView.dataPtr acc
  infoOwner : t.readU64 (infos + 56 * j + 32) = AccountView.ownerPtr acc

/-- One step of `targetMetasLoop`: the meta at `M` and the account info at `I` for `acc`, nothing else. -/
theorem targetStep {M I acc : UInt64} {w sg : UInt8} {s s1 s2 : SvmState} (hMI : M.toNat + 16 ≤ I.toNat)
    (hI : I.toNat + 56 < 2 ^ 64) (hAcc : I.toNat + 56 ≤ (acc + ABI.accDataLenOffset).toNat)
    (hAccW : (acc + ABI.accDataLenOffset).toNat + 8 < 2 ^ 64)
    (h1 : CPI.writeMeta M acc w sg s = .ok () s1) (h2 : CPI.writeAccountInfo I acc s1 = .ok () s2) :
    s2.stackSp = s.stackSp ∧ s2.cpiHandler = s.cpiHandler ∧ s2.callerProgramId = s.callerProgramId ∧
    s2.txDataAllocated = s.txDataAllocated ∧
    (∀ x : UInt64, (x.toNat < M.toNat ∨ M.toNat + 16 ≤ x.toNat) → (x.toNat < I.toNat ∨ I.toNat + 56 ≤ x.toNat) →
      s2.mem x = s.mem x) ∧
    s2.readU64 M = AccountView.keyPtr acc ∧ s2.mem (M + 8) = w ∧ s2.readU64 I = AccountView.keyPtr acc ∧
    s2.readU64 (I + 8) = acc + ABI.accLamportsOffset ∧ s2.readU64 (I + 16) = s.readU64 (acc + ABI.accDataLenOffset) ∧
    s2.readU64 (I + 24) = AccountView.dataPtr acc ∧ s2.readU64 (I + 32) = AccountView.ownerPtr acc := by
  obtain ⟨a1, a2, a3, a4, mKey, mW, -, mF⟩ := writeMeta_ok_spec M acc w sg s s1 (by omega) h1
  obtain ⟨b1, b2, b3, b4, iKey, iLam, iLen, iData, iOwner, -, -, iF⟩ := writeAccountInfo_ok_spec I acc s1 s2 (by omega) h2
  have hM8 : (M + 8).toNat = M.toNat + 8 := u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hLen : s1.readU64 (acc + ABI.accDataLenOffset) = s.readU64 (acc + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => mF x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)
  refine ⟨by rw [b1, a1], by rw [b2, a2], by rw [b3, a3], by rw [b4, a4], fun x hx1 hx2 => ?_, ?_, ?_, iKey, iLam,
    by rw [iLen, hLen], iData, iOwner⟩
  · rw [iF x (by unfold inSpanNat; omega), mF x (by unfold inSpanNat; omega)]
  · rw [← mKey]; exact readU64_eq_of_memEqRange (by omega) fun x hx => iF x
      (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)
  · rw [iF _ (by unfold inSpanNat; omega), mW]

theorem targetMetasLoop_ok {metas infos views base flagsPtr i count lo : UInt64} {s s' : SvmState}
    (hm : metas.toNat + 16 * count.toNat ≤ infos.toNat) (hinf : infos.toNat + 56 * count.toNat ≤ lo.toNat)
    (hV : ∀ j : UInt64, j < count → Above lo (views + (base + j) * 8) 8)
    (hF : ∀ j : UInt64, j < count → Above lo (flagsPtr + j) 1)
    (hD : ∀ j : UInt64, j < count → Above lo (s.readU64 (views + (base + j) * 8) + ABI.accDataLenOffset) 8)
    (h : targetMetasLoop metas infos views base flagsPtr i count s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    s'.txDataAllocated = s.txDataAllocated ∧
    (∀ x : UInt64, (x.toNat < metas.toNat + 16 * i.toNat ∨
      (metas.toNat + 16 * count.toNat ≤ x.toNat ∧ x.toNat < infos.toNat + 56 * i.toNat) ∨
      infos.toNat + 56 * count.toNat ≤ x.toNat) → s'.mem x = s.mem x) ∧
    ∀ j : UInt64, i ≤ j → j < count →
      TargetEntry s' metas infos j (s.readU64 (views + (base + j) * 8)) (s.readU8 (flagsPtr + j))
        (s.readU64 (s.readU64 (views + (base + j) * 8) + ABI.accDataLenOffset)) := by
  rw [targetMetasLoop] at h
  by_cases hi : i < count
  · simp only [hi, ↓reduceDIte, bind_ok_iff, viewAt, loadU64_ok_iff, loadU8_ok_iff, and_assoc, exists_and_left,
      exists_eq_left] at h
    obtain ⟨_, s1, h1, _, s2, h2, hrec⟩ := h
    have hit : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hi
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
    have aM : (metas + 16 * i).toNat = metas.toNat + 16 * i.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_mul, show (16 : UInt64).toNat = 16 from rfl,
        Nat.mod_eq_of_lt (a := 16 * i.toNat) (by have := infos.toNat_lt; omega)]
      exact Nat.mod_eq_of_lt (by have := infos.toNat_lt; omega)
    have aI : (infos + 56 * i).toNat = infos.toNat + 56 * i.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_mul, show (56 : UInt64).toNat = 56 from rfl,
        Nat.mod_eq_of_lt (a := 56 * i.toNat) (by have := lo.toNat_lt; omega)]
      exact Nat.mod_eq_of_lt (by have := lo.toNat_lt; omega)
    have hDi := hD i hi
    obtain ⟨t1, t2, t3, t4, tF, tMK, tMW, tIK, tIL, tILen, tID, tIO⟩ :=
      targetStep (by omega) (by have := lo.toNat_lt; omega) (by have := hDi.1; omega) hDi.2 h1 h2
    have hS2 : SameAbove lo s s2 := fun x hx => tF x (by omega) (by omega)
    have rv : ∀ j : UInt64, j < count → s2.readU64 (views + (base + j) * 8) = s.readU64 (views + (base + j) * 8) :=
      fun j hj => readU64_of_sameAbove hS2 (hV j hj)
    obtain ⟨r1, r2, r3, r4, rF, rE⟩ := targetMetasLoop_ok hm hinf hV hF
      (fun j hj => by rw [rv j hj]; exact hD j hj) hrec
    clear hrec h1 h2
    refine ⟨by rw [r1, t1], by rw [r2, t2], by rw [r3, t3], by rw [r4, t4], fun x hx => ?_, fun j hij hjc => ?_⟩
    · rw [rF x (by rw [hi1]; omega), tF x (by omega) (by omega)]
    · by_cases hji : j = i
      · subst hji
        have keep : ∀ a : UInt64, (a.toNat + 8 ≤ metas.toNat + 16 * (j.toNat + 1) ∨
            (metas.toNat + 16 * count.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ infos.toNat + 56 * (j.toNat + 1))) →
            s'.readU64 a = s2.readU64 a := fun a ha =>
          readU64_eq_of_memEqRange (by have := lo.toNat_lt; omega) fun x hx => rF x
            (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; rw [hi1]; omega)
        have e8 : (infos + 56 * j + 8).toNat = infos.toNat + 56 * j.toNat + 8 :=
          by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; have := lo.toNat_lt; omega), aI]; rfl
        have e16 : (infos + 56 * j + 16).toNat = infos.toNat + 56 * j.toNat + 16 :=
          by rw [u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; have := lo.toNat_lt; omega), aI]; rfl
        have e24 : (infos + 56 * j + 24).toNat = infos.toNat + 56 * j.toNat + 24 :=
          by rw [u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; have := lo.toNat_lt; omega), aI]; rfl
        have e32 : (infos + 56 * j + 32).toNat = infos.toNat + 56 * j.toNat + 32 :=
          by rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; have := lo.toNat_lt; omega), aI]; rfl
        have eM8 : (metas + 16 * j + 8).toNat = metas.toNat + 16 * j.toNat + 8 :=
          by rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; have := infos.toNat_lt; omega), aM]; rfl
        exact ⟨by rw [keep _ (by left; omega), tMK], by rw [rF _ (by rw [hi1]; omega), tMW],
          by rw [keep _ (by right; omega), tIK], by rw [keep _ (by right; omega), tIL],
          by rw [keep _ (by right; omega), tILen], by rw [keep _ (by right; omega), tID],
          by rw [keep _ (by right; omega), tIO]⟩
      · have hij' : i + 1 ≤ j := by
          rw [UInt64.le_iff_toNat_le, hi1]
          have := UInt64.le_iff_toNat_le.mp hij
          have : j.toNat ≠ i.toNat := fun e => hji (UInt64.toNat_inj.mp e)
          omega
        have e := rE j hij' hjc
        rw [rv j hjc, show s2.readU8 (flagsPtr + j) = s.readU8 (flagsPtr + j) from hS2 _ (hF j hjc).1,
          readU64_of_sameAbove hS2 (hD j hjc)] at e
        exact e
  · simp only [hi, ↓reduceDIte, pure_ok_iff] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun j hj hjc => absurd (UInt64.lt_of_le_of_lt hj hjc) hi⟩
termination_by (count.toNat - i.toNat)
decreasing_by exact loop_dec ‹_›

/-- `a - L < c` (the runtime's window test) only for `a` in `[L, L + c)`, when that span does not wrap. -/
theorem in_window {a L c : UInt64} (h : a - L < c) (hL : L.toNat + c.toNat ≤ 2 ^ 64) :
    L.toNat ≤ a.toNat ∧ a.toNat < L.toNat + c.toNat := by
  have h1 := UInt64.lt_iff_toNat_lt.mp h
  rw [UInt64.toNat_sub] at h1
  have := a.toNat_lt; have := L.toNat_lt
  by_cases hle : L.toNat ≤ a.toNat
  · rw [show 2 ^ 64 - L.toNat + a.toNat = 2 ^ 64 + (a.toNat - L.toNat) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)] at h1
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega

theorem mem_decodeCpiInfos {m : UInt64 → UInt8} {p : UInt64} {n : Nat} {info : CpiAccountInfo} (hn : n < 2 ^ 64)
    (h : info ∈ decodeCpiInfos m p n) : ∃ j : UInt64, j.toNat < n ∧ info.infoPtr = p + 56 * j ∧
      info.keyPtr = memReadU64 m (p + 56 * j) ∧ info.lamportsPtr = memReadU64 m (p + 56 * j + 8) ∧
      info.dataLen = memReadU64 m (p + 56 * j + 16) ∧ info.dataPtr = memReadU64 m (p + 56 * j + 24) ∧
      info.ownerPtr = memReadU64 m (p + 56 * j + 32) := by
  induction n generalizing p with
  | zero => simp [decodeCpiInfos] at h
  | succ k ih =>
    simp only [decodeCpiInfos, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
    · obtain ⟨j, hj, e⟩ := ih (by omega) h
      have hj1 : (j + 1).toNat = j.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have ep : p + 56 + 56 * j = p + 56 * (j + 1) := by
        rw [UInt64.mul_add, UInt64.mul_one, UInt64.add_assoc, UInt64.add_comm 56]
      rw [ep] at e
      exact ⟨j + 1, by omega, e⟩

theorem any_decodeCpiMetas {m : UInt64 → UInt8} {p : UInt64} {n : Nat} {f : CpiAccountMeta → Bool} (hn : n < 2 ^ 64)
    (h : (decodeCpiMetas m p n).any f = true) : ∃ j : UInt64, j.toNat < n ∧
      f { pubkeyPtr := memReadU64 m (p + 16 * j), isWritable := m (p + 16 * j + 8) != 0,
          isSigner := m (p + 16 * j + 9) != 0 } = true := by
  induction n generalizing p with
  | zero => simp [decodeCpiMetas] at h
  | succ k ih =>
    simp only [decodeCpiMetas, List.any_cons, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, by simp, by simpa using h⟩
    · obtain ⟨j, hj, e⟩ := ih (by omega) h
      have hj1 : (j + 1).toNat = j.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have ep : p + 16 + 16 * j = p + 16 * (j + 1) := by
        rw [UInt64.mul_add, UInt64.mul_one, UInt64.add_assoc, UInt64.add_comm 16]
      rw [ep] at e
      exact ⟨j + 1, by omega, e⟩

theorem memW64_le {s : SvmState} {A x v : UInt64} (h : A.toNat + 8 ≤ x.toNat) : (s.writeU64 A v).mem x = s.mem x :=
  mem_write_out (Or.inr h) (by have := x.toNat_lt; omega)

theorem memW8_le {s : SvmState} {A x : UInt64} {v : UInt8} (h : A.toNat + 1 ≤ x.toNat) : (s.writeU8 A v).mem x = s.mem x :=
  mem_writeU8_outside s A x v (by unfold inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega)

/-- `writeSeeds` writes only the seed bytes and the seed array: memory from `hi` up is left alone. -/
theorem writeSeeds_above {seeds seedBytes realmPtr keyHashPtr bumpPtr hi : UInt64} {quorum : Bool} {s s' : SvmState}
    (h : writeSeeds seeds seedBytes realmPtr keyHashPtr bumpPtr quorum s = .ok () s')
    (hs : seeds.toNat + 64 ≤ hi.toNat) (hb : seedBytes.toNat + 16 ≤ hi.toNat) :
    ∀ x : UInt64, hi.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  have := hi.toNat_lt
  have b8 : (seedBytes + 8).toNat = seedBytes.toNat + 8 := u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have b9 : (seedBytes + 9).toNat = seedBytes.toNat + 9 := u64_add_toNat_noWrap (by have : (9 : UInt64).toNat = 9 := rfl; omega)
  have b10 : (seedBytes + 10).toNat = seedBytes.toNat + 10 := u64_add_toNat_noWrap (by have : (10 : UInt64).toNat = 10 := rfl; omega)
  have b11 : (seedBytes + 11).toNat = seedBytes.toNat + 11 := u64_add_toNat_noWrap (by have : (11 : UInt64).toNat = 11 := rfl; omega)
  have b12 : (seedBytes + 12).toNat = seedBytes.toNat + 12 := u64_add_toNat_noWrap (by have : (12 : UInt64).toNat = 12 := rfl; omega)
  have s8 : (seeds + 8).toNat = seeds.toNat + 8 := u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have s16 : (seeds + 16).toNat = seeds.toNat + 16 := u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)
  have s24 : (seeds + 24).toNat = seeds.toNat + 24 := u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega)
  have s32 : (seeds + 32).toNat = seeds.toNat + 32 := u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
  have s40 : (seeds + 40).toNat = seeds.toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have s48 : (seeds + 48).toNat = seeds.toNat + 48 := u64_add_toNat_noWrap (by have : (48 : UInt64).toNat = 48 := rfl; omega)
  have s56 : (seeds + 56).toNat = seeds.toNat + 56 := u64_add_toNat_noWrap (by have : (56 : UInt64).toNat = 56 := rfl; omega)
  intro x hx
  unfold writeSeeds writeSeed at h
  cases quorum <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, storeU64_ok_iff, storeU8_ok_iff, pure_ok_iff, and_assoc,
      exists_and_left, exists_eq_left, exists_const, UInt64.add_zero] at h <;>
    obtain ⟨_, rfl, rfl⟩ := h <;>
    simp (disch := omega) only [memW64_le, memW8_le]

/-- The authority's own account info gets no write window: every meta naming its key is read-only. -/
theorem no_write_window {m : UInt64 → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo} {keyA : UInt64}
    (hn : inv.metasLen.toNat < 2 ^ 64) (hkey : info.keyPtr = keyA)
    (hmeta : ∀ k : UInt64, k.toNat < inv.metasLen.toNat → m (inv.metasPtr + 16 * k + 8) ≠ 0 →
      memEq32 m keyA (memReadU64 m (inv.metasPtr + 16 * k)) = true → False) :
    cpiMetaAllowsWrite m inv info = false := by
  unfold cpiMetaAllowsWrite
  split
  · rfl
  · rw [Bool.eq_false_iff]; intro hany
    obtain ⟨k, hk, hf⟩ := any_decodeCpiMetas hn hany
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hf
    exact hmeta k hk hf.1 (hkey ▸ hf.2)

/-- Every write window of another account's info (lamports, owner, data length, data and its growth room) lies in
    that account's region, so it misses `a`. -/
theorem foreign_window_miss {m : UInt64 → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo} {a v dl : UInt64}
    (hlam : info.lamportsPtr = v + ABI.accLamportsOffset) (hown : info.ownerPtr = v + ABI.accOwnerOffset)
    (hdp : info.dataPtr = v + ABI.accDataOffset) (hdl : info.dataLen = dl)
    (hip : info.infoPtr.toNat + 24 ≤ a.toNat) (hv : v.toNat + 88 + dl.toNat + 10240 < 2 ^ 64)
    (ha : a.toNat < v.toNat ∨ v.toNat + 88 + dl.toNat + 10240 ≤ a.toNat) :
    ¬ (a - info.lamportsPtr < 8) ∧
    (memEq32 m info.ownerPtr inv.progKeyPtr = false ∨
     (info.dataLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE ∧
      ¬ (a - info.ownerPtr < 32) ∧
      ¬ (a - (info.infoPtr + 16) < 8) ∧
      ¬ (a - (info.lamportsPtr + 8) < 8) ∧
      ¬ (a - info.dataPtr < info.dataLen + MAX_PERMITTED_DATA_INCREASE))) := by
  have e72 : (v + ABI.accLamportsOffset).toNat = v.toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have e40 : (v + ABI.accOwnerOffset).toNat = v.toNat + 40 :=
    u64_add_toNat_noWrap (by have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)
  have e88 : (v + ABI.accDataOffset).toNat = v.toNat + 88 :=
    u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)
  have e80 : (v + ABI.accLamportsOffset + 8).toNat = v.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by rw [e72]; have : (8 : UInt64).toNat = 8 := rfl; omega), e72]; rfl
  have eG : (dl + MAX_PERMITTED_DATA_INCREASE).toNat = dl.toNat + 10240 :=
    u64_add_toNat_noWrap (by have : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl; omega)
  have hip16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 :=
    u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; have := a.toNat_lt; omega)
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have c32 : (32 : UInt64).toNat = 32 := rfl
  subst hdl
  rw [hlam, hown, hdp]
  refine ⟨fun h => ?_, Or.inr ⟨UInt64.le_iff_toNat_le.mpr (by rw [eG]; omega), fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_⟩⟩
  · have := in_window h (by rw [e72, c8]; omega); rw [e72, c8] at this; omega
  · have := in_window h (by rw [e40, c32]; omega); rw [e40, c32] at this; omega
  · have := in_window h (by rw [hip16, c8]; have := a.toNat_lt; omega); rw [hip16, c8] at this; omega
  · have := in_window h (by rw [e80, c8]; omega); rw [e80, c8] at this; omega
  · have := in_window h (by rw [e88, eG]; omega); rw [e88, eG] at this; omega

theorem memEq32_true {s : SvmState} {a b : UInt64} (h : memEq32 s.mem a b = true) : readPubkey s a = readPubkey s b := by
  simp only [memEq32, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  simp only [readPubkey]; rw [← memReadU64_eq, ← memReadU64_eq, h0, ← memReadU64_eq, ← memReadU64_eq, h1,
    ← memReadU64_eq, ← memReadU64_eq, h2, ← memReadU64_eq, ← memReadU64_eq, h3]

theorem readPubkey_of_sameAbove_i {lo p : UInt64} {s t : SvmState} (h : SameAbove lo s t) (ha : Above lo p 32) :
    readPubkey t p = readPubkey s p := by
  have e : ∀ c : UInt64, c.toNat ≤ 24 → t.readU64 (p + c) = s.readU64 (p + c) := fun c hc => by
    have : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by have := ha.2; omega)
    exact readU64_of_sameAbove h ⟨by have := ha.1; omega, by have := ha.2; omega⟩
  have e0 := e 0 (by decide); simp only [UInt64.add_zero] at e0
  simp only [readPubkey, e0, e 8 (by decide), e 16 (by decide), e 24 (by decide)]

/-- Where the runtime puts what `invokeTarget` touches, relative to the stack pointer `s.stackSp` when it starts:
    its buffer fits below; the account views, flags, the authority's account and every target account lie above, each
    account region `[v, v + 88 + data length + 10240)` (header, data and growth room) without wrapping; a target account
    is either the authority itself (the runtime resolves a repeat to the first entry) or apart from it; and every
    target account with the authority's key is flagged read-only (`checkInstruction_signer_only`). -/
structure InvokeLayout (s : SvmState) (authority views base flagsPtr count : UInt64) : Prop where
  room : 2440 ≤ s.stackSp.toNat
  countLe : count.toNat ≤ 32
  authAbove : s.stackSp.toNat ≤ authority.toNat
  authFits : authority.toNat + 88 + (s.readU64 (authority + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64
  viewsAbove : ∀ j : UInt64, j < count → Above s.stackSp (views + (base + j) * 8) 8
  flagsAbove : ∀ j : UInt64, j < count → Above s.stackSp (flagsPtr + j) 1
  accAbove : ∀ j : UInt64, j < count → s.stackSp.toNat ≤ (s.readU64 (views + (base + j) * 8)).toNat
  accFits : ∀ j : UInt64, j < count → (s.readU64 (views + (base + j) * 8)).toNat + 88
    + (s.readU64 (s.readU64 (views + (base + j) * 8) + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64
  accApart : ∀ j : UInt64, j < count → s.readU64 (views + (base + j) * 8) = authority ∨
    (s.readU64 (views + (base + j) * 8)).toNat + 88
      + (s.readU64 (s.readU64 (views + (base + j) * 8) + ABI.accDataLenOffset)).toNat + 10240 ≤ authority.toNat ∨
    authority.toNat + 88 + (s.readU64 (authority + ABI.accDataLenOffset)).toNat + 10240
      ≤ (s.readU64 (views + (base + j) * 8)).toNat
  signerOnly : ∀ j : UInt64, j < count →
    readPubkey s (AccountView.keyPtr (s.readU64 (views + (base + j) * 8))) = readPubkey s (AccountView.keyPtr authority) →
    s.readU8 (flagsPtr + j) &&& WRITABLE = 0

/-- The steps of `invokeTarget` up to the call: the state `sI` it calls with holds a meta and an account info for
    every target account, the instruction points at the metas, and memory from the stack pointer up is unchanged. -/
theorem invokeTarget_steps {target authority views base flagsPtr payloadPtr payloadLen count : UInt64} {quorum : Bool}
    {s s' : SvmState} (hL : InvokeLayout s authority views base flagsPtr count)
    (h : invokeTarget target authority views base flagsPtr payloadPtr payloadLen count quorum s = .ok () s') :
    ∃ (sI : SvmState) (rc : UInt64),
      sysInvokeSignedC (s.stackSp - 2440) (s.stackSp - 2440 + 552) count (s.stackSp - 2440 + 2424) 1 sI = .ok rc s' ∧
      SameAbove s.stackSp s sI ∧
      memReadU64 sI.mem (s.stackSp - 2440 + 8) = s.stackSp - 2440 + 40 ∧
      memReadU64 sI.mem (s.stackSp - 2440 + 16) = count ∧
      ∀ j : UInt64, j < count →
        TargetEntry sI (s.stackSp - 2440 + 40) (s.stackSp - 2440 + 552) j (s.readU64 (views + (base + j) * 8))
          (s.readU8 (flagsPtr + j)) (s.readU64 (s.readU64 (views + (base + j) * 8) + ABI.accDataLenOffset)) := by
  have hroom := hL.room; have hc := hL.countLe
  unfold invokeTarget at h
  simp only [bind_ok_iff, stackAlloc_ok_iff, storeU64_ok_iff, require_ok_iff, MAX_ACCOUNTS, UInt64.reduceAdd,
    UInt64.reduceMul, UInt64.reduceAnd, UInt64.add_assoc, and_assoc, exists_and_left, exists_eq_left] at h
  obtain ⟨_, s1, hWS, _, _, _, sL, hLoop, _, sI, hWI, rc, s2, hInv, -, rfl⟩ := h
  refine ⟨sI, rc, hInv, ?_⟩
  clear hInv
  generalize hb : s.stackSp - 2440 = buf at hWS hLoop hWI ⊢
  have hspl := s.stackSp.toNat_lt
  have hbuf : buf.toNat + 2440 = s.stackSp.toNat := by
    subst hb; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have : (2440 : UInt64).toNat = 2440 := rfl; omega))]
    have : (2440 : UInt64).toNat = 2440 := rfl; omega
  have a40 : (buf + 40).toNat = buf.toNat + 40 :=
    u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have a552 : (buf + 552).toNat = buf.toNat + 552 :=
    u64_add_toNat_noWrap (by have : (552 : UInt64).toNat = 552 := rfl; omega)
  have a2344 : (buf + 2344).toNat = buf.toNat + 2344 :=
    u64_add_toNat_noWrap (by have : (2344 : UInt64).toNat = 2344 := rfl; omega)
  have a2360 : (buf + 2360).toNat = buf.toNat + 2360 :=
    u64_add_toNat_noWrap (by have : (2360 : UInt64).toNat = 2360 := rfl; omega)
  have a2424 : (buf + 2424).toNat = buf.toNat + 2424 :=
    u64_add_toNat_noWrap (by have : (2424 : UInt64).toNat = 2424 := rfl; omega)
  have a2432 : (buf + 2432).toNat = buf.toNat + 2432 :=
    u64_add_toNat_noWrap (by have : (2432 : UInt64).toNat = 2432 := rfl; omega)
  -- The seeds and the signer array: below the stack pointer.
  have hS1 : SameAbove s.stackSp s s1 := fun x hx => by
    rw [writeSeeds_above (hi := s.stackSp) hWS (by rw [a2360]; omega) (by rw [a2344]; omega) x hx]; try rfl
  generalize hs0 : (s1.writeU64 (buf + 2424) (buf + 2360)).writeU64 (buf + 2432) 4 = s0 at hLoop
  have hA0 : SameAbove s.stackSp s s0 := fun x hx => by
    rw [← hs0, memW64_le (by rw [a2432]; omega), memW64_le (by rw [a2424]; omega), hS1 x hx]
  have hD : ∀ j : UInt64, j < count → Above s.stackSp (s.readU64 (views + (base + j) * 8) + ABI.accDataLenOffset) 8 :=
    fun j hj => by
      have h1 := hL.accAbove j hj; have h2 := hL.accFits j hj
      have : (s.readU64 (views + (base + j) * 8) + ABI.accDataLenOffset).toNat
          = (s.readU64 (views + (base + j) * 8)).toNat + 80 :=
        u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      exact ⟨by omega, by omega⟩
  have rv : ∀ j : UInt64, j < count → s0.readU64 (views + (base + j) * 8) = s.readU64 (views + (base + j) * 8) :=
    fun j hj => readU64_of_sameAbove hA0 (hL.viewsAbove j hj)
  obtain ⟨-, -, -, -, lF, lE⟩ := targetMetasLoop_ok (lo := s.stackSp) (by rw [a40, a552]; omega) (by rw [a552]; omega)
    hL.viewsAbove hL.flagsAbove (fun j hj => by rw [rv j hj]; exact hD j hj) hLoop
  have hAL : SameAbove s.stackSp s sL := fun x hx => by
    rw [lF x (Or.inr (Or.inr (by rw [a552]; omega))), hA0 x hx]
  obtain ⟨-, -, -, -, -, iMp, iNm, -, -, iF⟩ := writeInstruction_ok_spec buf (AccountView.keyPtr target) (buf + 40) count
    payloadPtr payloadLen sL sI (by omega) hWI
  have keepR : ∀ a : UInt64, buf.toNat + 40 ≤ a.toNat → a.toNat + 8 < 2 ^ 64 → sI.readU64 a = sL.readU64 a :=
    fun a h1 h2 => readU64_eq_of_memEqRange (by omega) fun x hx => iF x
      (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)
  refine ⟨fun x hx => by rw [iF x (by unfold inSpanNat; omega), hAL x hx], iMp, iNm, fun j hj => ?_⟩
  have e := lE j UInt64.zero_le hj
  rw [rv j hj, show s0.readU8 (flagsPtr + j) = s.readU8 (flagsPtr + j) from hA0 _ (hL.flagsAbove j hj).1,
    readU64_of_sameAbove hA0 (hD j hj)] at e
  have hjt := UInt64.lt_iff_toNat_lt.mp hj
  have sM : (buf + 40 + 16 * j).toNat = buf.toNat + 40 + 16 * j.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, a40, show (16 : UInt64).toNat = 16 from rfl, Nat.mod_eq_of_lt (a := 16 * j.toNat) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have sI0 : (buf + 552 + 56 * j).toNat = buf.toNat + 552 + 56 * j.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, a552, show (56 : UInt64).toNat = 56 from rfl, Nat.mod_eq_of_lt (a := 56 * j.toNat) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have off : ∀ (p : UInt64) (c : UInt64), c.toNat ≤ 32 → p.toNat + 40 < 2 ^ 64 → (p + c).toNat = p.toNat + c.toNat :=
    fun p c hc hp => u64_add_toNat_noWrap (by omega)
  have c8 : (8 : UInt64).toNat = 8 := rfl; have c16 : (16 : UInt64).toNat = 16 := rfl
  have c24 : (24 : UInt64).toNat = 24 := rfl; have c32 : (32 : UInt64).toNat = 32 := rfl
  exact ⟨by rw [keepR _ (by omega) (by omega)]; exact e.metaKey,
    by rw [iF _ (by unfold inSpanNat; rw [off _ 8 (by decide) (by omega), sM, c8]; omega)]; exact e.metaW,
    by rw [keepR _ (by omega) (by omega)]; exact e.infoKey,
    by rw [keepR _ (by rw [off _ 8 (by decide) (by omega), sI0, c8]; omega) (by rw [off _ 8 (by decide) (by omega), sI0, c8]; omega)]; exact e.infoLam,
    by rw [keepR _ (by rw [off _ 16 (by decide) (by omega), sI0, c16]; omega) (by rw [off _ 16 (by decide) (by omega), sI0, c16]; omega)]; exact e.infoLen,
    by rw [keepR _ (by rw [off _ 24 (by decide) (by omega), sI0, c24]; omega) (by rw [off _ 24 (by decide) (by omega), sI0, c24]; omega)]; exact e.infoData,
    by rw [keepR _ (by rw [off _ 32 (by decide) (by omega), sI0, c32]; omega) (by rw [off _ 32 (by decide) (by omega), sI0, c32]; omega)]; exact e.infoOwner⟩

/-- **The called program cannot change the authority's data.** After a successful `invokeTarget`, every byte of the
    authority account's data is what it was: the guard passes the authority read-only, so it gets no write window, and
    every other account's windows lie in that account's own region. -/
theorem invokeTarget_preserves_authority {target authority views base flagsPtr payloadPtr payloadLen count : UInt64}
    {quorum : Bool} {s s' : SvmState} (hL : InvokeLayout s authority views base flagsPtr count)
    (h : invokeTarget target authority views base flagsPtr payloadPtr payloadLen count quorum s = .ok () s') :
    ∀ x : UInt64, (AccountView.dataPtr authority).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr authority).toNat + (s.readU64 (authority + ABI.accDataLenOffset)).toNat →
      s'.mem x = s.mem x := by
  obtain ⟨sI, rc, hInv, hAI, hMp, hNm, hE⟩ := invokeTarget_steps hL h
  have hroom := hL.room; have hc := hL.countLe; have hA1 := hL.authAbove; have hA2 := hL.authFits
  have hspl := s.stackSp.toNat_lt
  have hbuf : (s.stackSp - 2440).toNat + 2440 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have : (2440 : UInt64).toNat = 2440 := rfl; omega))]
    have : (2440 : UInt64).toNat = 2440 := rfl; omega
  have hdp : (AccountView.dataPtr authority).toNat = authority.toNat + 88 :=
    u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)
  have keyAbove : ∀ v : UInt64, s.stackSp.toNat ≤ v.toNat → v.toNat + 88 < 2 ^ 64 →
      Above s.stackSp (AccountView.keyPtr v) 32 := fun v h1 h2 => by
    have : (AccountView.keyPtr v).toNat = v.toNat + 8 :=
      u64_add_toNat_noWrap (by have : ABI.accKeyOffset.toNat = 8 := rfl; omega)
    exact ⟨by omega, by omega⟩
  intro x hx1 hx2
  rw [← hAI x (by omega)]
  apply sysInvokeSignedC_preserves_foreign_account_data _ _ _ _ _ sI s' rc hInv x
  intro inv info hinfo hmaw
  obtain ⟨j, hj, eIP, eK, eL, eDL, eDP, eO⟩ := mem_decodeCpiInfos (n := count.toNat) (by omega) hinfo
  have jc : j < count := UInt64.lt_iff_toNat_lt.mpr hj
  have e := hE j jc
  rw [memReadU64_eq, e.infoKey] at eK
  rw [memReadU64_eq, e.infoLam] at eL
  rw [memReadU64_eq, e.infoLen] at eDL
  rw [memReadU64_eq, e.infoData] at eDP
  rw [memReadU64_eq, e.infoOwner] at eO
  have hf1 := hL.accAbove j jc; have hf2 := hL.accFits j jc
  rcases hL.accApart j jc with hv | hv | hv
  · -- The authority's own info: no meta lets the callee write it.
    exfalso
    have hlen : inv.metasLen = count := hNm
    have hptr : inv.metasPtr = s.stackSp - 2440 + 40 := hMp
    have hno := no_write_window (m := sI.mem) (inv := inv) (info := info) (keyA := AccountView.keyPtr authority)
      (by rw [hlen]; omega) (by rw [eK, hv]) (fun k hk hw hq => by
        rw [hlen] at hk; rw [hptr] at hw hq
        have kc : k < count := UInt64.lt_iff_toNat_lt.mpr hk
        have ek := hE k kc
        rw [memReadU64_eq, ek.metaKey] at hq
        have heq := memEq32_true hq
        rw [readPubkey_of_sameAbove_i hAI (keyAbove _ hA1 (by omega)),
          readPubkey_of_sameAbove_i hAI (keyAbove _ (hL.accAbove k kc) (by have := hL.accFits k kc; omega))] at heq
        have hz := hL.signerOnly k kc heq.symm
        rw [ek.metaW, hz] at hw
        exact hw rfl)
    rw [hno] at hmaw; cases hmaw
  all_goals
    have hip : info.infoPtr.toNat + 24 ≤ x.toNat := by
      rw [eIP, UInt64.toNat_add, UInt64.toNat_mul, show (56 : UInt64).toNat = 56 from rfl,
        Nat.mod_eq_of_lt (a := 56 * j.toNat) (by omega)]
      have : ((s.stackSp - 2440 + 552)).toNat = (s.stackSp - 2440).toNat + 552 :=
        u64_add_toNat_noWrap (by have : (552 : UInt64).toNat = 552 := rfl; omega)
      rw [this, Nat.mod_eq_of_lt (by omega)]; omega
    exact foreign_window_miss eL eO eDP eDL hip hf2 (by omega)

end FalconGuardLean.Proofs
