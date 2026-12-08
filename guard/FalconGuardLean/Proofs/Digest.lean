/-
  The guard's digest: `digest` writes SHA-256 of exactly the signed message, read from memory as it was.
-/
import FalconGuardLean.Proofs.Pure

open LeanSVM LeanSVM.Verify FalconGuardLean.Guard

namespace FalconGuardLean.Proofs

/-- Bytes `[p, p + n)` lie at or above `lo`, without wrapping. -/
def Above (lo p : UInt64) (n : Nat) : Prop := lo.toNat ≤ p.toNat ∧ p.toNat + n < 2 ^ 64

theorem readBytes_congr {s1 s2 : SvmState} {p : UInt64} {n : Nat}
    (h : ∀ x : UInt64, inSpanNat p n x → s1.mem x = s2.mem x) (hw : p.toNat + n < 2 ^ 64) :
    s1.readBytes p n = s2.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [SvmState.readBytes]
    have h1 : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (by simp; omega)
    rw [show s1.readU8 p = s2.readU8 p from h p ⟨Nat.le_refl _, by omega⟩, ih ?_ (by omega)]
    intro x ⟨hx1, hx2⟩; exact h x ⟨by omega, by omega⟩

/-- Memory at or above `lo` is unchanged from `s` to `s'`. -/
def SameAbove (lo : UInt64) (s s' : SvmState) : Prop := ∀ x : UInt64, lo.toNat ≤ x.toNat → s'.mem x = s.mem x

theorem readBytes_of_sameAbove {lo p : UInt64} {n : Nat} {s s' : SvmState} (h : SameAbove lo s s')
    (ha : Above lo p n) : s'.readBytes p n = s.readBytes p n :=
  readBytes_congr (fun x hx => h x (by have := hx.1; have := ha.1; omega)) ha.2

theorem readU64_of_sameAbove {lo p : UInt64} {s s' : SvmState} (h : SameAbove lo s s') (ha : Above lo p 8) :
    s'.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange (by have := ha.2; omega) (fun x hx => h x (by unfold inSpan at hx; have := ha.1; omega))

theorem off_toNat {vals j c : UInt64} {n : Nat} (hv : vals.toNat + n < 2 ^ 64) (hj : j.toNat * 32 + c.toNat < n) :
    (vals + (j * 32 + c)).toNat = vals.toNat + j.toNat * 32 + c.toNat := by
  have hj32 : (j * 32).toNat = j.toNat * 32 := by
    rw [UInt64.toNat_mul, show (32 : UInt64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hjc : (j * 32 + c).toNat = j.toNat * 32 + c.toNat := by
    rw [UInt64.toNat_add, hj32, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, hjc, Nat.mod_eq_of_lt (by omega)]; omega

/-- The hash entries `digestAccountsLoop` writes for account `j`: its key (32 bytes) and its flag byte. -/
def AccountEntry (s : SvmState) (vals flagsPtr j : UInt64) (key : UInt64) : Prop :=
  s.readU64 (vals + j * 32) = key ∧ s.readU64 (vals + (j * 32 + 8)) = 32 ∧
  s.readU64 (vals + (j * 32 + 16)) = flagsPtr + j ∧ s.readU64 (vals + (j * 32 + 24)) = 1

theorem readU64_write_disj {s : SvmState} {a b v : UInt64}
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 8 < 2 ^ 64) :
    (s.writeU64 a v).readU64 b = s.readU64 b :=
  readU64_eq_of_memEqRange (by omega) fun x hx =>
    mem_writeU64_outside_span s a x v (by omega)
      (by unfold inSpan at hx ⊢; have : (8 : UInt64).toNat = 8 := rfl; omega)

theorem mem_write_out {s : SvmState} {a x v : UInt64} (h : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat)
    (ha : a.toNat + 8 < 2 ^ 64) : (s.writeU64 a v).mem x = s.mem x :=
  mem_writeU64_outside_span s a x v (by omega) (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)

theorem digestAccountsLoop_ok {vals views base flagsPtr i count : UInt64} {s s' : SvmState}
    (hv : vals.toNat + count.toNat * 32 < 2 ^ 64)
    (hViews : ∀ j : UInt64, j < count → vals.toNat + count.toNat * 32 ≤ (views + (base + j) * 8).toNat
      ∧ (views + (base + j) * 8).toNat + 8 < 2 ^ 64)
    (h : digestAccountsLoop vals views base flagsPtr i count s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    (∀ x : UInt64, (x.toNat < vals.toNat + i.toNat * 32 ∨ vals.toNat + count.toNat * 32 ≤ x.toNat) →
      s'.mem x = s.mem x) ∧
    (∀ j : UInt64, i ≤ j → j < count →
      AccountEntry s' vals flagsPtr j (AccountView.keyPtr (s.readU64 (views + (base + j) * 8)))) := by
  rw [digestAccountsLoop] at h
  by_cases hi : i < count
  · simp only [hi, ↓reduceDIte, bind_ok_iff, viewAt, loadU64_ok_iff, storeU64_ok_iff, and_assoc, exists_and_left,
      exists_eq_left] at h
    obtain ⟨_, _, _, _, hrest⟩ := h
    obtain ⟨hsp, hcpi, hframe, hentries⟩ := digestAccountsLoop_ok hv hViews hrest
    have hit : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hi
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
    have a0 : (vals + i * 32).toNat = vals.toNat + i.toNat * 32 := by
      have := off_toNat (c := 0) (j := i) hv (by simp; omega); simpa using this
    have a8 := off_toNat (c := 8) (j := i) hv (by simp; omega)
    have a16 := off_toNat (c := 16) (j := i) hv (by simp; omega)
    have a24 := off_toNat (c := 24) (j := i) hv (by simp; omega)
    simp only [show (8 : UInt64).toNat = 8 from rfl, show (16 : UInt64).toNat = 16 from rfl,
      show (24 : UInt64).toNat = 24 from rfl] at a8 a16 a24
    -- The four writes touch only `[vals + 32 i, vals + 32 i + 32)`.
    have hw4 : ∀ x : UInt64, (x.toNat < vals.toNat + i.toNat * 32 ∨ vals.toNat + i.toNat * 32 + 32 ≤ x.toNat) →
        ((((s.writeU64 (vals + i * 32) (AccountView.keyPtr (s.readU64 (views + (base + i) * 8)))).writeU64
          (vals + (i * 32 + 8)) 32).writeU64 (vals + (i * 32 + 16)) (flagsPtr + i)).writeU64
          (vals + (i * 32 + 24)) 1).mem x = s.mem x := by
      intro x hx
      rw [mem_write_out (by omega) (by omega), mem_write_out (by omega) (by omega),
        mem_write_out (by omega) (by omega), mem_write_out (by omega) (by omega)]
    refine ⟨hsp, hcpi, ?_, ?_⟩
    · intro x hx
      rw [hframe x (by omega), hw4 x (by omega)]
    · intro j hij hjc
      by_cases hji : j = i
      · subst hji
        -- Entry `i`: written here, then left alone by the rest of the loop.
        have keep : ∀ b : UInt64, b.toNat + 8 ≤ vals.toNat + j.toNat * 32 + 32 → vals.toNat + j.toNat * 32 ≤ b.toNat →
            s'.readU64 b = _ := fun b hb1 hb2 =>
          readU64_eq_of_memEqRange (by omega) fun x hx => hframe x
            (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [keep _ (by omega) (by omega), readU64_write_disj (by omega) (by omega) (by omega),
            readU64_write_disj (by omega) (by omega) (by omega), readU64_write_disj (by omega) (by omega) (by omega),
            SvmState.readU64_writeU64_same]
        · rw [keep _ (by omega) (by omega), readU64_write_disj (by omega) (by omega) (by omega),
            readU64_write_disj (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]
        · rw [keep _ (by omega) (by omega), readU64_write_disj (by omega) (by omega) (by omega),
            SvmState.readU64_writeU64_same]
        · rw [keep _ (by omega) (by omega), SvmState.readU64_writeU64_same]
      · have hij' : i + 1 ≤ j := by
          rw [UInt64.le_iff_toNat_le, hi1]
          have := UInt64.le_iff_toNat_le.mp hij; have : j.toNat ≠ i.toNat := fun e => hji (UInt64.toNat_inj.mp e)
          omega
        have e := hentries j hij' hjc
        obtain ⟨hvj, hvj8⟩ := hViews j hjc
        rw [readU64_eq_of_memEqRange (by omega) fun x hx => hw4 x
          (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)] at e
        exact e
  · simp only [hi, ↓reduceDIte, pure_ok_iff] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨rfl, rfl, fun _ _ => rfl, fun j hj hjc => absurd (UInt64.lt_of_le_of_lt hj hjc) hi⟩
termination_by (count.toNat - i.toNat)
decreasing_by exact loop_dec ‹_›

/-- The single-action domain, the Rust guard's `DOMAIN` (ASCII, so one byte per character). -/
def DOMAIN : List UInt8 := "quantperp/falcon-portfolio/execute/v1".toList.map (fun c => c.toNat.toUInt8)

theorem add_cancel_beq (p a b : UInt64) : (p + a == p + b) = (a == b) := by
  by_cases h : a = b
  · subst h; rw [beq_self_eq_true, beq_self_eq_true]
  · have : p + a ≠ p + b := fun e => h ((UInt64.add_right_inj p).mp e)
    rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr h]

theorem self_beq_add (p k : UInt64) : (p == p + k) = (0 == k) := by
  rw [← add_cancel_beq p 0 k, UInt64.add_zero]

theorem writeDomain_ok {p : UInt64} {s s' : SvmState} (h : writeDomain p s = .ok () s') :
    s'.readBytes p 37 = DOMAIN ∧ s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, (∀ k : UInt64, k < 37 → x ≠ p + k) → s'.mem x = s.mem x := by
  unfold writeDomain at h
  simp only [bind_ok_iff, storeU64_ok_iff, storeU8_ok_iff, exists_eq_left, exists_const] at h
  subst h
  refine ⟨?_, rfl, rfl, ?_⟩
  · simp only [SvmState.readBytes, SvmState.readU8, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16,
      SvmState.writeU8, UInt64.add_assoc, UInt64.reduceAdd, add_cancel_beq, self_beq_add, UInt64.add_zero]
    simp (config := { decide := true }) only [↓reduceIte, beq_self_eq_true]
  · intro x hx
    have hne : ∀ c : UInt64, c < 37 → (x == p + c) = false := fun c hc => beq_eq_false_iff_ne.mpr (hx c hc)
    have h0 : (x == p) = false := by simpa using hne 0 (by decide)
    simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, UInt64.add_assoc,
      UInt64.reduceAdd, UInt64.add_zero, h0]
    simp (disch := decide) only [hne, Bool.false_eq_true, ↓reduceIte]

theorem readSliceVec_append (s : SvmState) (p : UInt64) (a b : Nat) :
    s.readSliceVec p (a + b) = s.readSliceVec p a ++ s.readSliceVec (p + 16 * a.toUInt64) b := by
  induction a generalizing p with
  | zero => simp [SvmState.readSliceVec]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [SvmState.readSliceVec, ih, List.append_assoc]
    congr 3
    rw [UInt64.add_assoc]; congr 1
    rw [show (a + 1).toUInt64 = a.toUInt64 + 1 from UInt64.ofNat_add a 1, UInt64.mul_add, UInt64.mul_one,
      UInt64.add_comm]

/-- Each account's hash entries, from account `j`: its key's 32 bytes, then its flag byte. -/
def accountsBytes (s : SvmState) (key : UInt64 → UInt64) (flagsPtr : UInt64) (j : UInt64) : Nat → List UInt8
  | 0 => []
  | k + 1 => s.readBytes (key j) 32 ++ s.readBytes (flagsPtr + j) 1 ++ accountsBytes s key flagsPtr (j + 1) k

theorem readSliceVec_accounts (s : SvmState) (p flagsPtr : UInt64) (key : UInt64 → UInt64) (n : Nat) (j : UInt64)
    (hent : ∀ i : Nat, i < n → AccountEntry s p flagsPtr (j + i.toUInt64) (key (j + i.toUInt64))) :
    s.readSliceVec (p + j * 32) (2 * n) = accountsBytes s key flagsPtr j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    obtain ⟨e0, e8, e16, e24⟩ := hent 0 (by omega)
    simp only [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero] at e0 e8 e16 e24
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [SvmState.readSliceVec, accountsBytes, List.append_assoc]
    simp only [UInt64.add_assoc, UInt64.reduceAdd] at e0 e8 e16 e24 ⊢
    rw [e0, e8, e16, e24]
    have hstep : p + (j * 32 + 32) = p + (j + 1) * 32 := by rw [UInt64.succ_mul]
    rw [hstep, ih (j + 1) fun i hi => by
      have := hent (i + 1) (by omega)
      rwa [show j + (i + 1).toUInt64 = j + 1 + i.toUInt64 by
        rw [show (i + 1).toUInt64 = i.toUInt64 + 1 from UInt64.ofNat_add i 1, ← UInt64.add_assoc,
          UInt64.add_assoc j, UInt64.add_comm _ 1, ← UInt64.add_assoc]] at this]
    rfl

/-- A word written at `buf + c` leaves the word at `buf + d` alone when the two do not overlap (constant offsets). -/
theorem readU64_buf_ne {s : SvmState} {buf c d v : UInt64} (hB : buf.toNat + 1200 < 2 ^ 64)
    (hc : c.toNat ≤ 1192) (hd : d.toNat ≤ 1192) (hcd : c.toNat + 8 ≤ d.toNat ∨ d.toNat + 8 ≤ c.toNat) :
    (s.writeU64 (buf + c) v).readU64 (buf + d) = s.readU64 (buf + d) := by
  have e1 : (buf + c).toNat = buf.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  have e2 : (buf + d).toNat = buf.toNat + d.toNat := u64_add_toNat_noWrap (by omega)
  exact readU64_write_disj (by omega) (by omega) (by omega)

theorem mem_buf_out {s : SvmState} {buf c x v : UInt64} (hB : buf.toNat + 1200 < 2 ^ 64) (hc : c.toNat ≤ 1192)
    (hx : x.toNat < buf.toNat + c.toNat ∨ buf.toNat + c.toNat + 8 ≤ x.toNat) : (s.writeU64 (buf + c) v).mem x = s.mem x := by
  have e1 : (buf + c).toNat = buf.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  exact mem_write_out (by omega) (by omega)

/-- The digest's fourteen header words, `[buf + 48, buf + 160)`: seven (pointer, length) entries. -/
def header (s : SvmState) (buf progId authKey dataPtr targetKey flagsPtr : UInt64) : SvmState :=
  (((((((((((((s.writeU64 (buf + 48) buf).writeU64 (buf + 56) 37).writeU64 (buf + 64)
    progId).writeU64 (buf + 72) 32).writeU64 (buf + 80) authKey).writeU64 (buf + 88)
    32).writeU64 (buf + 96) dataPtr).writeU64 (buf + 104) 8).writeU64 (buf + 112) (dataPtr + 8)).writeU64
    (buf + 120) 8).writeU64 (buf + 128) targetKey).writeU64 (buf + 136) 32).writeU64
    (buf + 144) (flagsPtr - 1)).writeU64 (buf + 152) 1

theorem header_ok (s : SvmState) (buf progId authKey dataPtr targetKey flagsPtr : UInt64)
    (hB : buf.toNat + 1200 < 2 ^ 64) :
    let t := header s buf progId authKey dataPtr targetKey flagsPtr
    (∀ x : UInt64, (x.toNat < buf.toNat + 48 ∨ buf.toNat + 160 ≤ x.toNat) → t.mem x = s.mem x) ∧
    t.readU64 (buf + 48) = buf ∧ t.readU64 (buf + 56) = 37 ∧ t.readU64 (buf + 64) = progId ∧
    t.readU64 (buf + 72) = 32 ∧ t.readU64 (buf + 80) = authKey ∧ t.readU64 (buf + 88) = 32 ∧
    t.readU64 (buf + 96) = dataPtr ∧ t.readU64 (buf + 104) = 8 ∧ t.readU64 (buf + 112) = dataPtr + 8 ∧
    t.readU64 (buf + 120) = 8 ∧ t.readU64 (buf + 128) = targetKey ∧ t.readU64 (buf + 136) = 32 ∧
    t.readU64 (buf + 144) = flagsPtr - 1 ∧ t.readU64 (buf + 152) = 1 := by
  intro t
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [t, header]
    simp (disch := first | assumption | decide | (simp only [UInt64.reduceToNat]; omega)) only [mem_buf_out]
  · simp (disch := first | assumption | decide) only [t, header, readU64_buf_ne, SvmState.readU64_writeU64_same,
      and_self]

theorem accountsBytes_congr {s1 s2 : SvmState} {key1 key2 : UInt64 → UInt64} {flagsPtr : UInt64} (n : Nat)
    (j : UInt64) (h : ∀ i : Nat, i < n → s1.readBytes (key1 (j + i.toUInt64)) 32 = s2.readBytes (key2 (j + i.toUInt64)) 32
      ∧ s1.readBytes (flagsPtr + (j + i.toUInt64)) 1 = s2.readBytes (flagsPtr + (j + i.toUInt64)) 1) :
    accountsBytes s1 key1 flagsPtr j n = accountsBytes s2 key2 flagsPtr j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hk, hf⟩ := h 0 (by omega)
    simp only [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero] at hk hf
    simp only [accountsBytes, hk, hf]
    rw [ih (j + 1) fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show j + (i + 1).toUInt64 = j + 1 + i.toUInt64 by
        rw [show (i + 1).toUInt64 = i.toUInt64 + 1 from UInt64.ofNat_add i 1, ← UInt64.add_assoc,
          UInt64.add_assoc j, UInt64.add_comm _ 1, ← UInt64.add_assoc]] at this]

theorem readSliceVec_digest (t : SvmState) (buf progId authKey dataPtr targetKey flagsPtr payloadPtr payloadLen
    count : UInt64) (key : UInt64 → UInt64) (hc : count.toNat ≤ 32)
    (h48 : t.readU64 (buf + 48) = buf) (h56 : t.readU64 (buf + 56) = 37) (h64 : t.readU64 (buf + 64) = progId)
    (h72 : t.readU64 (buf + 72) = 32) (h80 : t.readU64 (buf + 80) = authKey) (h88 : t.readU64 (buf + 88) = 32)
    (h96 : t.readU64 (buf + 96) = dataPtr) (h104 : t.readU64 (buf + 104) = 8)
    (h112 : t.readU64 (buf + 112) = dataPtr + 8) (h120 : t.readU64 (buf + 120) = 8)
    (h128 : t.readU64 (buf + 128) = targetKey) (h136 : t.readU64 (buf + 136) = 32)
    (h144 : t.readU64 (buf + 144) = flagsPtr - 1) (h152 : t.readU64 (buf + 152) = 1)
    (hacc : ∀ i : Nat, i < count.toNat →
      AccountEntry t (buf + 160) flagsPtr (0 + i.toUInt64) (key (0 + i.toUInt64)))
    (hT0 : t.readU64 (buf + (160 + 32 * count)) = payloadPtr)
    (hT8 : t.readU64 (buf + (160 + 32 * count) + 8) = payloadLen) :
    t.readSliceVec (buf + 48) (8 + 2 * count).toNat =
      t.readBytes buf 37 ++ t.readBytes progId 32 ++ t.readBytes authKey 32 ++ t.readBytes dataPtr 8
        ++ t.readBytes (dataPtr + 8) 8 ++ t.readBytes targetKey 32 ++ t.readBytes (flagsPtr - 1) 1
        ++ accountsBytes t key flagsPtr 0 count.toNat ++ t.readBytes payloadPtr payloadLen.toNat := by
  have h2 : (2 * count).toNat = 2 * count.toNat := by
    rw [UInt64.toNat_mul, show (2 : UInt64).toNat = 2 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hn : (8 + 2 * count).toNat = 7 + (2 * count.toNat + 1) := by
    rw [UInt64.toNat_add, h2, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hn, readSliceVec_append, readSliceVec_append]
  have e7 : buf + 48 + 16 * (7 : Nat).toUInt64 = buf + 160 + 0 * 32 := by
    simp only [show (7 : Nat).toUInt64 = 7 from rfl, UInt64.add_assoc, UInt64.reduceMul, UInt64.reduceAdd,
      UInt64.zero_mul, UInt64.add_zero]
  have eT : buf + 160 + 0 * 32 + 16 * (2 * count.toNat).toUInt64 = buf + (160 + 32 * count) := by
    simp only [UInt64.zero_mul, UInt64.add_zero, UInt64.add_assoc]
    congr 2
    apply UInt64.toNat_inj.mp
    have e1 : (2 * count.toNat).toUInt64.toNat = 2 * count.toNat := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_mul, UInt64.toNat_mul, e1, show (16 : UInt64).toNat = 16 from rfl,
      show (32 : UInt64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [UInt64.add_assoc] at hT8
  rw [e7, readSliceVec_accounts t (buf + 160) flagsPtr key count.toNat 0 hacc, eT]
  simp only [SvmState.readSliceVec, UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceToNat, h48, h56, h64, h72, h80, h88, h96, h104, h112, h120, h128, h136, h144, h152, hT0, hT8,
    List.append_assoc, List.append_nil]

theorem cell_eq {t u : SvmState} {buf c : UInt64} (hB : buf.toNat + 1200 < 2 ^ 64) (hc : c.toNat + 8 ≤ 160)
    (hf : ∀ x : UInt64, x.toNat < buf.toNat + 160 → t.mem x = u.mem x) : t.readU64 (buf + c) = u.readU64 (buf + c) := by
  have e : (buf + c).toNat = buf.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  exact readU64_eq_of_memEqRange (by omega) fun x hx => hf x (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)

theorem tail_ok (t : SvmState) (T v1 v2 : UInt64) (hT : T.toNat + 16 < 2 ^ 64) :
    let u := (t.writeU64 T v1).writeU64 (T + 8) v2
    u.readU64 T = v1 ∧ u.readU64 (T + 8) = v2 ∧ u.cpiHandler = t.cpiHandler ∧
    ∀ x : UInt64, (x.toNat < T.toNat ∨ T.toNat + 16 ≤ x.toNat) → u.mem x = t.mem x := by
  intro u
  have e : (T + 8).toNat = T.toNat + 8 := u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  refine ⟨?_, SvmState.readU64_writeU64_same _ _ _, rfl, fun x hx => ?_⟩
  · simp only [u]; rw [readU64_write_disj (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]
  · simp only [u]; rw [mem_write_out (by omega) (by omega), mem_write_out (by omega) (by omega)]

theorem entry_keep {t u : SvmState} {p f j k : UInt64} {n : Nat} (hp : p.toNat + n * 32 < 2 ^ 64)
    (hj : j.toNat < n) (hf : ∀ x : UInt64, x.toNat < p.toNat + n * 32 → u.mem x = t.mem x)
    (he : AccountEntry t p f j k) : AccountEntry u p f j k := by
  have keep : ∀ c : UInt64, c.toNat ≤ 24 → u.readU64 (p + (j * 32 + c)) = t.readU64 (p + (j * 32 + c)) := by
    intro c hc
    have e := off_toNat (c := c) (j := j) hp (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hf x
      (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  obtain ⟨e0, e8, e16, e24⟩ := he
  have k0 := keep 0 (by decide)
  simp only [UInt64.add_zero] at k0
  exact ⟨k0 ▸ e0, (keep 8 (by decide)) ▸ e8, (keep 16 (by decide)) ▸ e16, (keep 24 (by decide)) ▸ e24⟩

/-- The message a single action's signature covers, read from memory: the Rust guard's `execution_digest` input. -/
def message (s : SvmState) (progId authority target dataPtr flagsPtr payloadPtr payloadLen views count : UInt64) :
    List UInt8 :=
  DOMAIN ++ s.readBytes progId 32 ++ s.readBytes (AccountView.keyPtr authority) 32 ++ s.readBytes dataPtr 8
    ++ s.readBytes (dataPtr + 8) 8 ++ s.readBytes (AccountView.keyPtr target) 32 ++ s.readBytes (flagsPtr - 1) 1
    ++ accountsBytes s (fun j => AccountView.keyPtr (s.readU64 (views + (2 + j) * 8))) flagsPtr 0 count.toNat
    ++ s.readBytes payloadPtr payloadLen.toNat

theorem writeBytes_cpiHandler (s : SvmState) (a : UInt64) (bs : List UInt8) :
    (s.writeBytes a bs).cpiHandler = s.cpiHandler := by
  induction bs generalizing s a with
  | nil => rfl
  | cons b bs ih => simp only [SvmState.writeBytes]; rw [ih]; rfl

theorem writeBytes_stackSp (s : SvmState) (a : UInt64) (bs : List UInt8) :
    (s.writeBytes a bs).stackSp = s.stackSp := by
  induction bs generalizing s a with
  | nil => rfl
  | cons b bs ih => simp only [SvmState.writeBytes]; rw [ih]; rfl

theorem sysSha256_stackSp {v n o : UInt64} {s s' : SvmState} {rc : UInt64} (h : sysSha256 v n o s = .ok rc s') :
    s'.stackSp = s.stackSp := by
  unfold sysSha256 at h; split at h <;> cases h
  · rfl
  · exact writeBytes_stackSp _ _ _

theorem sysSha256_cpiHandler {v n o : UInt64} {s s' : SvmState} {rc : UInt64} (h : sysSha256 v n o s = .ok rc s') :
    s'.cpiHandler = s.cpiHandler := by
  unfold sysSha256 at h; split at h <;> cases h
  · rfl
  · exact writeBytes_cpiHandler _ _ _

theorem above_sub {lo p : UInt64} {n m k : Nat} (h : Above lo p n) (hk : k + m ≤ n) (hpk : (p + k.toUInt64).toNat = p.toNat + k) :
    Above lo (p + k.toUInt64) m := ⟨by have := h.1; omega, by have := h.2; omega⟩

/-- Above-the-stack facts the digest needs, for `s` and stack pointer `sp`. -/
structure DigestInputs (s : SvmState) (sp out progId authority target dataPtr flagsPtr payloadPtr payloadLen views
    count : UInt64) : Prop where
  room : 1200 ≤ sp.toNat
  countLe : count.toNat ≤ 32
  progAbove : Above sp progId 32
  authAbove : Above sp (AccountView.keyPtr authority) 32
  dataAbove : Above sp dataPtr 16
  targetAbove : Above sp (AccountView.keyPtr target) 32
  flagsAbove : Above sp (flagsPtr - 1) (count.toNat + 1)
  payloadAbove : Above sp payloadPtr payloadLen.toNat
  outAbove : Above sp out 32
  viewsAbove : ∀ j : UInt64, j < count → Above sp (views + (2 + j) * 8) 8
  keysAbove : ∀ j : UInt64, j < count → Above sp (AccountView.keyPtr (s.readU64 (views + (2 + j) * 8))) 32

theorem digest_core {s s2 s3 s' : SvmState}
    {out progId authority target dataPtr flagsPtr payloadPtr payloadLen views count : UInt64}
    (hI : DigestInputs s s.stackSp out progId authority target dataPtr flagsPtr payloadPtr payloadLen views count)
    (hdom : writeDomain (s.stackSp - 1200) { s with stackSp := s.stackSp - 1200 } = .ok () s2)
    (hloop : digestAccountsLoop (s.stackSp - 1200 + 160) views 2 flagsPtr 0 count
      (header s2 (s.stackSp - 1200) progId (AccountView.keyPtr authority) dataPtr (AccountView.keyPtr target)
        flagsPtr) = .ok () s3)
    (hsha : sysSha256 (s.stackSp - 1200 + 48) (8 + 2 * count) out
      ((s3.writeU64 (s.stackSp - 1200 + (160 + 32 * count)) payloadPtr).writeU64
        (s.stackSp - 1200 + (160 + 32 * count) + 8) payloadLen) = .ok 0 s') :
    s'.readBytes out 32 =
        Sha256.hash (message s progId authority target dataPtr flagsPtr payloadPtr payloadLen views count)
      ∧ s'.cpiHandler = s.cpiHandler ∧ s'.stackSp = s.stackSp - 1200
      ∧ ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → ¬ inSpanNat out 32 x → s'.mem x = s.mem x := by
  obtain ⟨hroom, hc, hProg, hAuth, hData, hTarget, hFlags, hPay, hOut, hViews, hKeys⟩ := hI
  generalize hb : s.stackSp - 1200 = buf at hdom hloop hsha
  have hbuf : buf.toNat + 1200 = s.stackSp.toNat := by
    subst hb; rw [u64_sub_toNat_noWrap (by have : (1200 : UInt64).toNat = 1200 := rfl; omega)]
    have : (1200 : UInt64).toNat = 1200 := rfl; omega
  have hspl := s.stackSp.toNat_lt
  have hB : buf.toNat + 1200 < 2 ^ 64 := by omega
  have a160 : (buf + 160).toNat = buf.toNat + 160 :=
    u64_add_toNat_noWrap (by have : (160 : UInt64).toNat = 160 := rfl; omega)
  have hc32 : (32 * count).toNat = 32 * count.toNat := by
    rw [UInt64.toNat_mul, show (32 : UInt64).toNat = 32 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  generalize hT : buf + (160 + 32 * count) = T at hsha
  have aT : T.toNat = buf.toNat + 160 + 32 * count.toNat := by
    subst hT; rw [← UInt64.add_assoc, u64_add_toNat_noWrap (by omega), a160, hc32]
  -- The four stages and what each leaves alone.
  obtain ⟨hD, hDsp, hDcpi, hDframe⟩ := writeDomain_ok hdom
  have hD2 : ∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 37 ≤ x.toNat) → s2.mem x = s.mem x := by
    intro x hx; apply hDframe; intro k hk heq; subst heq
    have hk' := UInt64.lt_iff_toNat_lt.mp hk
    have : (37 : UInt64).toNat = 37 := rfl
    have : (buf + k).toNat = buf.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    omega
  obtain ⟨hHf, h48, h56, h64, h72, h80, h88, h96, h104, h112, h120, h128, h136, h144, h152⟩ :=
    header_ok s2 buf progId (AccountView.keyPtr authority) dataPtr (AccountView.keyPtr target) flagsPtr hB
  generalize hs16 : header s2 buf progId (AccountView.keyPtr authority) dataPtr (AccountView.keyPtr target) flagsPtr
    = s16 at hloop hHf h48 h56 h64 h72 h80 h88 h96 h104 h112 h120 h128 h136 h144 h152
  have hS16 : SameAbove s.stackSp s s16 := fun x hx => by
    rw [hHf x (by omega), hD2 x (by omega)]
  obtain ⟨hLsp, hLcpi, hLf, hLe⟩ := digestAccountsLoop_ok (vals := buf + 160) (by rw [a160]; omega)
    (fun j hj => by
      obtain ⟨h1, h2⟩ := hViews j hj
      exact ⟨by rw [a160]; omega, by omega⟩) hloop
  obtain ⟨hT0, hT8, hTcpi, hTf⟩ := tail_ok s3 T payloadPtr payloadLen (by omega)
  generalize hs19 : (s3.writeU64 T payloadPtr).writeU64 (T + 8) payloadLen = s19 at hsha hT0 hT8 hTcpi hTf
  have below : ∀ x : UInt64, x.toNat < buf.toNat + 160 → s19.mem x = s16.mem x := fun x hx => by
    rw [hTf x (by omega), hLf x (by left; rw [a160]; simp; omega)]
  have hS19 : SameAbove s.stackSp s s19 := fun x hx => by
    rw [hTf x (by omega), hLf x (by right; rw [a160]; omega), hS16 x hx]
  -- The hash input.
  have hkey : ∀ i : Nat, i < count.toNat → AccountEntry s19 (buf + 160) flagsPtr (0 + i.toUInt64)
      ((fun j => AccountView.keyPtr (s.readU64 (views + (2 + j) * 8))) (0 + i.toUInt64)) := by
    intro i hi
    have hi64 : (0 + i.toUInt64).toNat = i := by
      rw [UInt64.zero_add, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hlt : 0 + i.toUInt64 < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have e := hLe (0 + i.toUInt64) UInt64.zero_le hlt
    rw [readU64_of_sameAbove hS16 (by rw [UInt64.add_comm 2 (0 + i.toUInt64)]; exact (UInt64.add_comm 2 _) ▸ hViews _ hlt)] at e
    exact entry_keep (n := count.toNat) (by rw [a160]; omega) (by omega)
      (fun x hx => hTf x (by left; rw [a160] at hx; omega)) e
  have hslices := readSliceVec_digest s19 buf progId (AccountView.keyPtr authority) dataPtr
    (AccountView.keyPtr target) flagsPtr payloadPtr payloadLen count
    (fun j => AccountView.keyPtr (s.readU64 (views + (2 + j) * 8))) hc
    (by rw [cell_eq hB (by decide) below]; exact h48) (by rw [cell_eq hB (by decide) below]; exact h56)
    (by rw [cell_eq hB (by decide) below]; exact h64) (by rw [cell_eq hB (by decide) below]; exact h72)
    (by rw [cell_eq hB (by decide) below]; exact h80) (by rw [cell_eq hB (by decide) below]; exact h88)
    (by rw [cell_eq hB (by decide) below]; exact h96) (by rw [cell_eq hB (by decide) below]; exact h104)
    (by rw [cell_eq hB (by decide) below]; exact h112) (by rw [cell_eq hB (by decide) below]; exact h120)
    (by rw [cell_eq hB (by decide) below]; exact h128) (by rw [cell_eq hB (by decide) below]; exact h136)
    (by rw [cell_eq hB (by decide) below]; exact h144) (by rw [cell_eq hB (by decide) below]; exact h152)
    hkey (by rw [hT]; exact hT0) (by rw [hT]; exact hT8)
  -- SHA-256 over it.
  have hn : (8 + 2 * count).toNat = 8 + 2 * count.toNat := by
    have h2 : (2 * count).toNat = 2 * count.toNat := by
      rw [UInt64.toNat_mul, show (2 : UInt64).toNat = 2 from rfl]; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_add, h2, show (8 : UInt64).toNat = 8 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have a48 : (buf + 48).toNat = buf.toNat + 48 :=
    u64_add_toNat_noWrap (by have : (48 : UInt64).toNat = 48 := rfl; omega)
  obtain ⟨s'', hs'', hbytes, hframe⟩ := (sysSha256_spec (buf + 48) (8 + 2 * count) out s19).2
    (fun h0 => by have := hOut.1; rw [h0] at this; simp at this; try omega)
    (Or.inr fun h0 => by rw [h0] at a48; simp at a48; try omega)
    (UInt64.le_iff_toNat_le.mpr (by rw [hn]; simp; omega)) (by have := hOut.2; omega)
  rw [hs''] at hsha; cases hsha
  refine ⟨?_, ?_, ?_, fun x hx hno => ?_⟩
  · rw [hbytes, hslices]
    congr 1
    have hdom37 : s19.readBytes buf 37 = DOMAIN := by
      rw [← hD]; exact readBytes_congr (fun x hx => by
        rw [below x (by unfold inSpanNat at hx; omega), hHf x (by unfold inSpanNat at hx; omega)]) (by omega)
    have hd8 : (dataPtr + 8).toNat = dataPtr.toNat + 8 :=
      u64_add_toNat_noWrap (by have := hData.2; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have hfp : flagsPtr.toNat = (flagsPtr - 1).toNat + 1 := by
      have e : flagsPtr = (flagsPtr - 1) + 1 := by simp
      conv => lhs; rw [e]
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
      exact Nat.mod_eq_of_lt (by have := hFlags.2; omega)
    have hflag : ∀ i : Nat, i < count.toNat →
        (flagsPtr + (0 + i.toUInt64)).toNat = (flagsPtr - 1).toNat + 1 + i := by
      intro i hi
      have hi64 : (0 + i.toUInt64).toNat = i := by
        rw [UInt64.zero_add, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      rw [UInt64.toNat_add, hi64, hfp]; exact Nat.mod_eq_of_lt (by have := hFlags.2; omega)
    have hacc : accountsBytes s19 (fun j => AccountView.keyPtr (s.readU64 (views + (2 + j) * 8))) flagsPtr 0
        count.toNat = accountsBytes s (fun j => AccountView.keyPtr (s.readU64 (views + (2 + j) * 8))) flagsPtr 0
        count.toNat := by
      apply accountsBytes_congr
      intro i hi
      have hlt : 0 + i.toUInt64 < count := UInt64.lt_iff_toNat_lt.mpr (by
        rw [UInt64.zero_add, UInt64.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega)]; exact hi)
      refine ⟨readBytes_of_sameAbove hS19 (hKeys _ hlt), readBytes_of_sameAbove hS19 ?_⟩
      have := hflag i hi
      exact ⟨by have := hFlags.1; omega, by have := hFlags.2; omega⟩
    simp only [message, List.append_assoc, hdom37, hacc,
      readBytes_of_sameAbove hS19 hProg, readBytes_of_sameAbove hS19 hAuth, readBytes_of_sameAbove hS19 hTarget,
      readBytes_of_sameAbove hS19 hPay,
      readBytes_of_sameAbove hS19 (show Above s.stackSp (flagsPtr - 1) 1 from ⟨hFlags.1, by have := hFlags.2; omega⟩),
      readBytes_of_sameAbove hS19 (show Above s.stackSp dataPtr 8 from ⟨hData.1, by have := hData.2; omega⟩),
      readBytes_of_sameAbove hS19 (show Above s.stackSp (dataPtr + 8) 8 from
        ⟨by have := hData.1; omega, by have := hData.2; omega⟩)]
  · rw [sysSha256_cpiHandler hs'', hTcpi, hLcpi, ← hs16]
    show s2.cpiHandler = s.cpiHandler
    rw [hDcpi]
  · rw [sysSha256_stackSp hs'', ← hs19]
    show s3.stackSp = _
    rw [hLsp, ← hs16]
    show s2.stackSp = _
    rw [hDsp, ← hb]
  · rw [hframe x (by unfold inSpanNat at hno; omega), hS19 x hx]

/-- `digest` writes, at `out`, SHA-256 of `message` over memory as it was, and changes nothing else at or above the
    stack pointer. Everything it reads (program id, keys, nonce and expiry, flags, payload, account views) lies at or
    above the stack pointer, as the input and the caller's stack do (`DigestInputs`). -/
theorem digest_ok {out progId authority target dataPtr flagsPtr payloadPtr payloadLen views count : UInt64}
    {s s' : SvmState}
    (hI : DigestInputs s s.stackSp out progId authority target dataPtr flagsPtr payloadPtr payloadLen views count)
    (h : digest out progId authority target dataPtr flagsPtr payloadPtr payloadLen views count s = .ok () s') :
    s'.readBytes out 32 =
        Sha256.hash (message s progId authority target dataPtr flagsPtr payloadPtr payloadLen views count)
      ∧ s'.cpiHandler = s.cpiHandler ∧ s'.stackSp = s.stackSp - 1200
      ∧ ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → ¬ inSpanNat out 32 x → s'.mem x = s.mem x := by
  unfold digest at h
  simp only [bind_ok_iff, stackAlloc_ok_iff, storeU64_ok_iff, require_ok_iff, and_assoc, exists_and_left,
    exists_eq_left, MAX_ACCOUNTS, UInt64.reduceAdd, UInt64.reduceMul, UInt64.reduceAnd, UInt64.add_assoc] at h
  obtain ⟨_, s2, hdom, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s3, hloop, _, _, rc, _, hsha, hrc, rfl⟩ := h
  have hrc0 : rc = 0 := by simpa using hrc
  subst hrc0
  simp only [UInt64.add_zero] at hsha
  rw [show s.stackSp - 1200 + (160 + (32 * count + 8)) = s.stackSp - 1200 + (160 + 32 * count) + 8 by
    simp only [UInt64.add_assoc]] at hsha
  exact digest_core hI hdom hloop hsha

end FalconGuardLean.Proofs
