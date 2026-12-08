/-
  A successful `ExecuteBatch` asked the pinned Falcon verifier to check a signature over SHA-256 of the exact batch
  the instruction data spells out, against the key stored in the account, and the verifier said yes.
-/
import FalconGuardLean.Proofs.BatchDigest
import FalconGuardLean.Proofs.Nonce

open LeanSVM LeanSVM.Verify FalconGuardLean.Guard

namespace FalconGuardLean.Proofs

/-- The per-item checks only read. -/
theorem checkBatchLoop_pure (items views authority i k : UInt64) (progId : Ptr) :
    PureM (checkBatchLoop items views authority i k progId) := by
  rw [checkBatchLoop]
  unfold isPercolator isLimitMatcher
  pure_m
  all_goals first | exact checkInstruction_pure _ _ _ _ _ _ _ _ _ | exact checkBatchLoop_pure _ _ _ _ _ _
termination_by (k.toNat - i.toNat)
decreasing_by exact loop_dec ‹_›

/-- Item `i, i+1, ..` of the item table in `t` are what `decodeBatchLoop` reads from the instruction data in `s0`,
    starting at data offset `cursor` and views index `next`: each item's account count byte, its flags, the u16 length
    after them and its payload, with the checks the loop made. -/
def DecodedFrom (t s0 : SvmState) (items dataPtr dataLen N : UInt64) (cursor next i : UInt64) : Nat → Prop
  | 0 => True
  | m + 1 =>
    1 ≤ (s0.readU8 (dataPtr + cursor)).toNat ∧ (s0.readU8 (dataPtr + cursor)).toNat ≤ 32 ∧
    next.toNat + 1 + (s0.readU8 (dataPtr + cursor)).toNat ≤ N.toNat ∧
    cursor.toNat + 3 + (s0.readU8 (dataPtr + cursor)).toNat
      + (s0.readU16 (dataPtr + (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64))).toNat ≤ dataLen.toNat ∧
    t.readU64 (items + 48 * i + 0) = next ∧
    t.readU64 (items + 48 * i + 8) = (s0.readU8 (dataPtr + cursor)).toUInt64 ∧
    t.readU64 (items + 48 * i + 16) = dataPtr + (cursor + 1) ∧
    t.readU64 (items + 48 * i + 24) = dataPtr + (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64 + 2) ∧
    t.readU64 (items + 48 * i + 32)
      = (s0.readU16 (dataPtr + (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64))).toUInt64 ∧
    t.readU64 (items + 48 * i + 40) = dataPtr + cursor ∧
    DecodedFrom t s0 items dataPtr dataLen N
      (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64 + 2
        + (s0.readU16 (dataPtr + (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64))).toUInt64)
      (next + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64) (i + 1) m

theorem decode_c {dataLen cursor next N : UInt64} {cnt : UInt8}
    (hdw : dataLen.toNat + 70000 < 2 ^ 64) (hcur : cursor.toNat ≤ dataLen.toNat)
    (hnext : next.toNat ≤ N.toNat) (hN : N.toNat ≤ 72)
    (hc : (decide (cnt.toUInt64 ≥ 1) && decide (cnt.toUInt64 ≤ MAX_ACCOUNTS) && decide (next + 1 + cnt.toUInt64 ≤ N)
      && decide (cursor + 1 + cnt.toUInt64 + 2 ≤ dataLen)) = true) :
    1 ≤ cnt.toNat ∧ cnt.toNat ≤ 32 ∧ next.toNat + 1 + cnt.toNat ≤ N.toNat ∧ cursor.toNat + 3 + cnt.toNat ≤ dataLen.toNat ∧
    (next + 1 + cnt.toUInt64).toNat = next.toNat + 1 + cnt.toNat ∧
    (cursor + 1 + cnt.toUInt64).toNat = cursor.toNat + 1 + cnt.toNat ∧
    (cursor + 1 + cnt.toUInt64 + 2).toNat = cursor.toNat + 3 + cnt.toNat := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  have c1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c1)
  have c2 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c2)
  have c3 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c3)
  have c4 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c4)
  have hcn := cnt.toNat_lt
  simp only [UInt8.toNat_toUInt64, MAX_ACCOUNTS, UInt64.reduceToNat] at c1 c2 c3 c4
  have e1 : (next + 1 + cnt.toUInt64).toNat = next.toNat + 1 + cnt.toNat := by
    rw [u64_add_toNat_noWrap, u64_add_toNat_noWrap] <;> simp <;> omega
  have e0 : (cursor + 1 + cnt.toUInt64).toNat = cursor.toNat + 1 + cnt.toNat := by
    rw [u64_add_toNat_noWrap, u64_add_toNat_noWrap] <;> simp <;> omega
  have e2 : (cursor + 1 + cnt.toUInt64 + 2).toNat = cursor.toNat + 3 + cnt.toNat := by
    rw [u64_add_toNat_noWrap, e0] <;> simp <;> omega
  rw [e1] at c3; rw [e2] at c4
  exact ⟨by omega, by omega, c3, c4, e1, e0, e2⟩

theorem decode_l {dataLen cursor : UInt64} {cnt : UInt8} {len : UInt16}
    (hdw : dataLen.toNat + 70000 < 2 ^ 64) (hc4 : cursor.toNat + 3 + cnt.toNat ≤ dataLen.toNat)
    (e2 : (cursor + 1 + cnt.toUInt64 + 2).toNat = cursor.toNat + 3 + cnt.toNat)
    (hl : (decide (len.toUInt64 ≥ 1) && decide (cursor + 1 + cnt.toUInt64 + 2 + len.toUInt64 ≤ dataLen)) = true) :
    cursor.toNat + 3 + cnt.toNat + len.toNat ≤ dataLen.toNat ∧
    (cursor + 1 + cnt.toUInt64 + 2 + len.toUInt64).toNat = cursor.toNat + 3 + cnt.toNat + len.toNat := by
  simp only [Bool.and_eq_true] at hl
  have l2 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hl.2)
  have hln := len.toNat_lt
  have e3 : (cursor + 1 + cnt.toUInt64 + 2 + len.toUInt64).toNat = cursor.toNat + 3 + cnt.toNat + len.toNat := by
    rw [u64_add_toNat_noWrap, e2] <;> simp <;> omega
  rw [e3] at l2
  exact ⟨l2, e3⟩

/-- A u16 two bytes inside data that read as in `s0`. -/
theorem readU16_from {s s0 : SvmState} {a : UInt64} {lo : Nat} (hs : ∀ x : UInt64, lo ≤ x.toNat → s.mem x = s0.mem x)
    (ha : lo ≤ a.toNat) (hw : a.toNat + 2 < 2 ^ 64) : s.readU16 a = s0.readU16 a :=
  readU16_eq_of_memEqRange (by omega) fun x hx => hs x (by unfold inSpan at hx; omega)

/-- Six words written at `b + 0, 8, .., 40`. -/
def six (t : SvmState) (b v0 v1 v2 v3 v4 v5 : UInt64) : SvmState :=
  (((((t.writeU64 (b + 0) v0).writeU64 (b + 8) v1).writeU64 (b + 16) v2).writeU64 (b + 24) v3).writeU64 (b + 32) v4).writeU64
    (b + 40) v5

theorem six_ok (t : SvmState) (b v0 v1 v2 v3 v4 v5 : UInt64) (hb : b.toNat + 48 < 2 ^ 64) :
    (∀ x : UInt64, (x.toNat < b.toNat ∨ b.toNat + 48 ≤ x.toNat) → (six t b v0 v1 v2 v3 v4 v5).mem x = t.mem x) ∧
    (six t b v0 v1 v2 v3 v4 v5).readU64 (b + 0) = v0 ∧ (six t b v0 v1 v2 v3 v4 v5).readU64 (b + 8) = v1 ∧
    (six t b v0 v1 v2 v3 v4 v5).readU64 (b + 16) = v2 ∧ (six t b v0 v1 v2 v3 v4 v5).readU64 (b + 24) = v3 ∧
    (six t b v0 v1 v2 v3 v4 v5).readU64 (b + 32) = v4 ∧ (six t b v0 v1 v2 v3 v4 v5).readU64 (b + 40) = v5 := by
  have e : ∀ c : UInt64, c.toNat ≤ 40 → (b + c).toNat = b.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have e0 := e 0 (by decide); have e8 := e 8 (by decide); have e16 := e 16 (by decide)
  have e24 := e 24 (by decide); have e32 := e 32 (by decide); have e40 := e 40 (by decide)
  simp only [UInt64.reduceToNat] at e0 e8 e16 e24 e32 e40
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [six]
    rw [mem_write_out (by omega) (by omega), mem_write_out (by omega) (by omega), mem_write_out (by omega) (by omega),
      mem_write_out (by omega) (by omega), mem_write_out (by omega) (by omega), mem_write_out (by omega) (by omega)]
  · simp only [six]
    rw [readU64_write_disj (by omega) (by omega) (by omega), readU64_write_disj (by omega) (by omega) (by omega),
      readU64_write_disj (by omega) (by omega) (by omega), readU64_write_disj (by omega) (by omega) (by omega),
      readU64_write_disj (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]
  · simp only [six]
    rw [readU64_write_disj (by omega) (by omega) (by omega), readU64_write_disj (by omega) (by omega) (by omega),
      readU64_write_disj (by omega) (by omega) (by omega), readU64_write_disj (by omega) (by omega) (by omega),
      SvmState.readU64_writeU64_same]
  · simp only [six]
    rw [readU64_write_disj (by omega) (by omega) (by omega), readU64_write_disj (by omega) (by omega) (by omega),
      readU64_write_disj (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]
  · simp only [six]
    rw [readU64_write_disj (by omega) (by omega) (by omega), readU64_write_disj (by omega) (by omega) (by omega),
      SvmState.readU64_writeU64_same]
  · simp only [six]
    rw [readU64_write_disj (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]
  · simp only [six]; rw [SvmState.readU64_writeU64_same]

/-- What `decodeBatchLoop` leaves in its item table: items `i..k-1` decoded from the data (`DecodedFrom`), writing
    nothing outside `[items + 48 i, items + 384)`. The data lies above the table and reads as in `s0`. -/
theorem decodeBatchLoop_content {items dataPtr dataLen cursor next i k N : UInt64} {r : UInt64 × UInt64}
    {s0 s s' : SvmState} (hk : k.toNat ≤ 8) (hw : items.toNat + 384 < 2 ^ 64)
    (hdata : items.toNat + 384 ≤ dataPtr.toNat) (hdw : dataPtr.toNat + dataLen.toNat + 70000 < 2 ^ 64)
    (hN : N.toNat ≤ 72) (hnext : next.toNat ≤ N.toNat) (hcur : cursor.toNat ≤ dataLen.toNat)
    (hs : ∀ x : UInt64, items.toNat + 384 ≤ x.toNat → s.mem x = s0.mem x)
    (h : decodeBatchLoop items dataPtr dataLen cursor next i k N s = .ok r s') :
    (∀ x : UInt64, (x.toNat < items.toNat + 48 * i.toNat ∨ items.toNat + 384 ≤ x.toNat) → s'.mem x = s.mem x) ∧
    DecodedFrom s' s0 items dataPtr dataLen N cursor next i (k.toNat - i.toNat) := by
  rw [decodeBatchLoop] at h
  by_cases hi : i < k
  · simp only [hi, ↓reduceDIte, bind_ok_iff, require_ok_iff, loadU8_ok_iff, loadU16_ok_iff, storeU64_ok_iff,
      and_assoc, exists_and_left, exists_eq_left] at h
    obtain ⟨-, hc, hl, _, _, _, _, _, _, _, _, _, hrest⟩ := h
    have hit : i.toNat < 8 := by have := UInt64.lt_iff_toNat_lt.mp hi; omega
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hm : (48 * i).toNat = 48 * i.toNat := by
      rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl]; exact Nat.mod_eq_of_lt (by omega)
    have hb : (items + 48 * i).toNat = items.toNat + 48 * i.toNat := by rw [u64_add_toNat_noWrap (by omega), hm]
    -- The data reads as in s0.
    have hcp : (dataPtr + cursor).toNat = dataPtr.toNat + cursor.toNat := u64_add_toNat_noWrap (by omega)
    have hC : s.readU8 (dataPtr + cursor) = s0.readU8 (dataPtr + cursor) := hs _ (by omega)
    rw [hC] at hc hl hrest
    obtain ⟨c1, c2, c3, c4, e1, e0, e2⟩ := decode_c (by omega) hcur hnext hN hc
    have hla : (dataPtr + (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64)).toNat
        = dataPtr.toNat + (cursor.toNat + 1 + (s0.readU8 (dataPtr + cursor)).toNat) := by
      rw [u64_add_toNat_noWrap (by omega), e0]
    have hL := readU16_from hs (a := dataPtr + (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64)) (by omega)
      (by omega)
    rw [hL] at hl hrest
    obtain ⟨l2, e3⟩ := decode_l (by omega) c4 e2 hl
    have hrest' : decodeBatchLoop items dataPtr dataLen
        (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64 + 2
          + (s0.readU16 (dataPtr + (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64))).toUInt64)
        (next + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64) (i + 1) k N
        (six s (items + 48 * i) next (s0.readU8 (dataPtr + cursor)).toUInt64 (dataPtr + (cursor + 1))
          (dataPtr + (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64 + 2))
          (s0.readU16 (dataPtr + (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64))).toUInt64
          (dataPtr + cursor)) = .ok r s' := hrest
    obtain ⟨hsf, r0, r8, r16, r24, r32, r40⟩ := six_ok s (items + 48 * i) next (s0.readU8 (dataPtr + cursor)).toUInt64
      (dataPtr + (cursor + 1)) (dataPtr + (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64 + 2))
      (s0.readU16 (dataPtr + (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64))).toUInt64 (dataPtr + cursor)
      (by omega)
    obtain ⟨hf', hD'⟩ := decodeBatchLoop_content (s0 := s0) hk hw hdata hdw hN (by omega) (by omega)
      (fun x hx => by rw [hsf x (by right; rw [hb]; omega)]; exact hs x hx) hrest'
    have keep : ∀ c : UInt64, c.toNat ≤ 40 → s'.readU64 (items + 48 * i + c)
        = (six s (items + 48 * i) next (s0.readU8 (dataPtr + cursor)).toUInt64 (dataPtr + (cursor + 1))
          (dataPtr + (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64 + 2))
          (s0.readU16 (dataPtr + (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64))).toUInt64
          (dataPtr + cursor)).readU64 (items + 48 * i + c) := fun c hc => by
      have e : (items + 48 * i + c).toNat = items.toNat + 48 * i.toNat + c.toNat := by
        rw [u64_add_toNat_noWrap (by omega), hb]
      exact readU64_eq_of_memEqRange (by omega) fun x hx => hf' x (by
        unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; left; rw [hi1]; omega)
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hf' x (by rcases hx with hx | hx; · left; rw [hi1]; omega
                    · right; exact hx), hsf x (by rcases hx with hx | hx; · left; rw [hb]; omega
                                                  · right; rw [hb]; omega)]
    · rw [show k.toNat - i.toNat = (k.toNat - (i + 1).toNat) + 1 by
        have := UInt64.lt_iff_toNat_lt.mp hi; omega]
      exact ⟨c1, c2, c3, l2, by rw [keep 0 (by decide), r0], by rw [keep 8 (by decide), r8],
        by rw [keep 16 (by decide), r16], by rw [keep 24 (by decide), r24], by rw [keep 32 (by decide), r32],
        by rw [keep 40 (by decide), r40], hD'⟩
  · simp only [hi, ↓reduceDIte, pure_ok_iff] at h
    obtain ⟨-, rfl⟩ := h
    have : k.toNat - i.toNat = 0 := by
      have : ¬ i.toNat < k.toNat := fun h => hi (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    rw [this]
    exact ⟨fun _ _ => rfl, trivial⟩
termination_by (k.toNat - i.toNat)
decreasing_by exact loop_dec ‹_›

/-- The decoded table survives steps that leave `[items, items + 384)` alone. -/
theorem decodedFrom_congr {t t' s0 : SvmState} {items dataPtr dataLen N : UInt64} (hw : items.toNat + 384 < 2 ^ 64)
    (hag : ∀ x : UInt64, items.toNat ≤ x.toNat → x.toNat < items.toNat + 384 → t'.mem x = t.mem x) :
    ∀ (m : Nat) (cursor next i : UInt64), i.toNat + m ≤ 8 →
      DecodedFrom t s0 items dataPtr dataLen N cursor next i m → DecodedFrom t' s0 items dataPtr dataLen N cursor next i m
  | 0, _, _, _, _, _ => trivial
  | m + 1, cursor, next, i, hm, ⟨c1, c2, c3, c4, t0, t8, t16, t24, t32, t40, rest⟩ => by
    have hm8 : (48 * i).toNat = 48 * i.toNat := by
      rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl]; exact Nat.mod_eq_of_lt (by omega)
    have hb : (items + 48 * i).toNat = items.toNat + 48 * i.toNat := by rw [u64_add_toNat_noWrap (by omega), hm8]
    have keep : ∀ c : UInt64, c.toNat ≤ 40 → t'.readU64 (items + 48 * i + c) = t.readU64 (items + 48 * i + c) :=
      fun c hc => by
        have e : (items + 48 * i + c).toNat = items.toNat + 48 * i.toNat + c.toNat := by
          rw [u64_add_toNat_noWrap (by omega), hb]
        exact readU64_eq_of_memEqRange (by omega) fun x hx => hag x
          (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    exact ⟨c1, c2, c3, c4, by rw [keep 0 (by decide), t0], by rw [keep 8 (by decide), t8], by rw [keep 16 (by decide), t16],
      by rw [keep 24 (by decide), t24], by rw [keep 32 (by decide), t32], by rw [keep 40 (by decide), t40],
      decodedFrom_congr hw hag m _ _ (i + 1) (by omega) rest⟩

theorem next_step {next N : UInt64} {c : Nat} (hN : N.toNat ≤ 72) (hc : c ≤ 32) (h : next.toNat + 1 + c ≤ N.toNat)
    (cu : UInt64) (hcu : cu.toNat = c) : (next + 1 + cu).toNat = next.toNat + 1 + c := by
  rw [u64_add_toNat_noWrap, u64_add_toNat_noWrap] <;> simp <;> omega

theorem idx_toNat {next j : UInt64} (hn : next.toNat ≤ 72) (hj : j.toNat ≤ 300) :
    (next + 1 + j).toNat = next.toNat + 1 + j.toNat := by
  rw [u64_add_toNat_noWrap, u64_add_toNat_noWrap] <;> simp <;> omega

/-- The hash entries a decoded batch takes: at most 2 per item plus 2 per views index it spans. -/
theorem entries_bound {t s0 : SvmState} {items dataPtr dataLen N : UInt64} (hN : N.toNat ≤ 72) :
    ∀ (m : Nat) (cursor next i : UInt64), next.toNat ≤ N.toNat → DecodedFrom t s0 items dataPtr dataLen N cursor next i m →
      batchEntries t items i m + 2 * next.toNat ≤ 2 * m + 2 * N.toNat
  | 0, _, next, _, hn, _ => by
    simp only [batchEntries]; omega
  | m + 1, cursor, next, i, _, ⟨c1, c2, c3, c4, t0, t8, t16, t24, t32, t40, rest⟩ => by
    have e := next_step hN c2 c3 (s0.readU8 (dataPtr + cursor)).toUInt64 (UInt8.toNat_toUInt64 _)
    have ih := entries_bound hN m _ _ (i + 1) (by rw [e]; exact c3) rest
    rw [e] at ih
    simp only [batchEntries, t8, UInt8.toNat_toUInt64]
    omega

/-- The batch's items as the instruction data spells them out, from data offset `cursor` and views index `next`
    (structure read in `s0`, bytes in `u`): per item its target's key, its account count byte, each account's key and
    flag, the u16 length and the payload. -/
def dataItemsBytes (u s0 : SvmState) (dataPtr views cursor next : UInt64) : Nat → List UInt8
  | 0 => []
  | m + 1 =>
    itemBytes u (AccountView.keyPtr (s0.readU64 (views + next * 8))) (dataPtr + cursor) (dataPtr + (cursor + 1))
      (s0.readU8 (dataPtr + cursor)).toUInt64
      (dataPtr + (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64 + 2))
      (s0.readU16 (dataPtr + (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64))).toUInt64
      (fun j => AccountView.keyPtr (s0.readU64 (views + (next + 1 + j) * 8)))
    ++ dataItemsBytes u s0 dataPtr views
      (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64 + 2
        + (s0.readU16 (dataPtr + (cursor + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64))).toUInt64)
      (next + 1 + (s0.readU8 (dataPtr + cursor)).toUInt64) m

theorem itemBytes_keyf {u : SvmState} {key cp fp cnt pl ln : UInt64} {kf1 kf2 : UInt64 → UInt64}
    (h : ∀ j : UInt64, j < cnt → kf1 j = kf2 j) : itemBytes u key cp fp cnt pl ln kf1 = itemBytes u key cp fp cnt pl ln kf2 := by
  have hacc : accountsBytes u kf1 fp 0 cnt.toNat = accountsBytes u kf2 fp 0 cnt.toNat := by
    apply accountsBytes_congr
    intro i hi
    have hlt : 0 + i.toUInt64 < cnt := UInt64.lt_iff_toNat_lt.mpr (by
      rw [UInt64.zero_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := cnt.toNat_lt; omega)]; exact hi)
    exact ⟨by rw [h _ hlt], rfl⟩
  simp only [itemBytes, hacc]

/-- The item table's view of the batch is the instruction data's: what the digest hashes is what the data says. -/
theorem batchItems_of_decoded {u t s0 : SvmState} {items views dataPtr dataLen N : UInt64} (hN : N.toNat ≤ 72)
    (hv : ∀ idx : UInt64, idx.toNat < N.toNat → t.readU64 (views + idx * 8) = s0.readU64 (views + idx * 8)) :
    ∀ (m : Nat) (cursor next i : UInt64), DecodedFrom t s0 items dataPtr dataLen N cursor next i m →
      batchItemsBytes u t items views i m = dataItemsBytes u s0 dataPtr views cursor next m
  | 0, _, _, _, _ => rfl
  | m + 1, cursor, next, i, ⟨c1, c2, c3, c4, t0, t8, t16, t24, t32, t40, rest⟩ => by
    have e := next_step hN c2 c3 (s0.readU8 (dataPtr + cursor)).toUInt64 (UInt8.toNat_toUInt64 _)
    simp only [batchItemsBytes, dataItemsBytes, t0, t8, t16, t24, t32, t40,
      batchItems_of_decoded hN hv m _ _ (i + 1) rest, hv next (by omega)]
    congr 1
    apply itemBytes_keyf
    intro j hj
    have hj' := UInt64.lt_iff_toNat_lt.mp hj
    simp only [UInt8.toNat_toUInt64] at hj'
    rw [hv _ (by rw [idx_toNat (by omega) (by omega)]; omega)]

/-- Item `j` of the table in `t`, decoded from data offset `c` with views index `nx` (structure read in `s0`). -/
structure ItemAt (t s0 : SvmState) (items dataPtr dataLen N j c nx : UInt64) : Prop where
  cnt1 : 1 ≤ (s0.readU8 (dataPtr + c)).toNat
  cnt32 : (s0.readU8 (dataPtr + c)).toNat ≤ 32
  span : nx.toNat + 1 + (s0.readU8 (dataPtr + c)).toNat ≤ N.toNat
  fits : c.toNat + 3 + (s0.readU8 (dataPtr + c)).toNat
    + (s0.readU16 (dataPtr + (c + 1 + (s0.readU8 (dataPtr + c)).toUInt64))).toNat ≤ dataLen.toNat
  t0 : t.readU64 (items + 48 * j + 0) = nx
  t8 : t.readU64 (items + 48 * j + 8) = (s0.readU8 (dataPtr + c)).toUInt64
  t16 : t.readU64 (items + 48 * j + 16) = dataPtr + (c + 1)
  t24 : t.readU64 (items + 48 * j + 24) = dataPtr + (c + 1 + (s0.readU8 (dataPtr + c)).toUInt64 + 2)
  t32 : t.readU64 (items + 48 * j + 32) = (s0.readU16 (dataPtr + (c + 1 + (s0.readU8 (dataPtr + c)).toUInt64))).toUInt64
  t40 : t.readU64 (items + 48 * j + 40) = dataPtr + c

theorem decoded_at {t s0 : SvmState} {items dataPtr dataLen N : UInt64} :
    ∀ (m : Nat) (cursor next i j : UInt64), i.toNat + m ≤ 8 → i.toNat ≤ j.toNat → j.toNat < i.toNat + m →
      DecodedFrom t s0 items dataPtr dataLen N cursor next i m → ∃ c nx, ItemAt t s0 items dataPtr dataLen N j c nx
  | 0, _, _, _, _, _, h1, h2, _ => by omega
  | m + 1, cursor, next, i, j, hm, h1, h2, ⟨c1, c2, c3, c4, t0, t8, t16, t24, t32, t40, rest⟩ => by
    by_cases hij : j.toNat = i.toNat
    · have : j = i := UInt64.toNat_inj.mp hij
      subst this
      exact ⟨cursor, next, c1, c2, c3, c4, t0, t8, t16, t24, t32, t40⟩
    · have hi1 : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      exact decoded_at m _ _ (i + 1) j (by omega) (by omega) (by omega) rest

theorem itemReads_of {t s0 : SvmState} {items dataPtr dataLen N j c nx lo views : UInt64} (hN : N.toNat ≤ 72)
    (hA : ItemAt t s0 items dataPtr dataLen N j c nx) (hT : Above lo (items + 48 * j) 48)
    (hV : ∀ idx : UInt64, idx.toNat < N.toNat → Above lo (views + idx * 8) 8) : ItemReads t lo views items j := by
  refine ⟨hT, by rw [hA.t8]; simpa using hA.cnt32, by rw [hA.t0]; exact hV nx (by have := hA.span; omega), fun jj hjj => ?_⟩
  rw [hA.t0]
  rw [hA.t8] at hjj
  have h := UInt64.lt_iff_toNat_lt.mp hjj
  simp only [UInt8.toNat_toUInt64] at h
  have := hA.span; have := hA.cnt32
  exact hV _ (by rw [idx_toNat (by omega) (by omega)]; omega)

theorem itemBytes_of {t s0 : SvmState} {items dataPtr dataLen N j c nx lo views : UInt64} (hN : N.toNat ≤ 72)
    (hA : ItemAt t s0 items dataPtr dataLen N j c nx) (hD : Above lo dataPtr dataLen.toNat)
    (hK : ∀ idx : UInt64, idx.toNat < N.toNat → Above lo (AccountView.keyPtr (t.readU64 (views + idx * 8))) 32) :
    ItemBytesAbove t lo views items j := by
  obtain ⟨c1, c2, c3, c4, t0, t8, t16, t24, t32, t40⟩ := hA
  have hd1 := hD.1; have hd2 := hD.2
  have hcn := (s0.readU8 (dataPtr + c)).toNat_lt
  have e0 : (c + 1 + (s0.readU8 (dataPtr + c)).toUInt64).toNat = c.toNat + 1 + (s0.readU8 (dataPtr + c)).toNat := by
    rw [u64_add_toNat_noWrap, u64_add_toNat_noWrap] <;> simp <;> omega
  have e2 : (c + 1 + (s0.readU8 (dataPtr + c)).toUInt64 + 2).toNat = c.toNat + 3 + (s0.readU8 (dataPtr + c)).toNat := by
    rw [u64_add_toNat_noWrap, e0] <;> simp <;> omega
  have ec : (dataPtr + c).toNat = dataPtr.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  have ec1 : (dataPtr + (c + 1)).toNat = dataPtr.toNat + c.toNat + 1 := by
    rw [u64_add_toNat_noWrap, u64_add_toNat_noWrap] <;> simp <;> omega
  have ep : (dataPtr + (c + 1 + (s0.readU8 (dataPtr + c)).toUInt64 + 2)).toNat
      = dataPtr.toNat + c.toNat + 3 + (s0.readU8 (dataPtr + c)).toNat := by
    rw [u64_add_toNat_noWrap (by omega), e2]; omega
  refine ⟨by rw [t0]; exact hK nx (by omega), by rw [t40]; exact ⟨by omega, by omega⟩,
    by rw [t16, t8]; simp only [UInt8.toNat_toUInt64]; exact ⟨by omega, by omega⟩,
    by rw [t24, t32]; simp only [UInt16.toNat_toUInt64]; exact ⟨by omega, by omega⟩, fun jj hjj => ?_⟩
  rw [t0]
  rw [t8] at hjj
  have h := UInt64.lt_iff_toNat_lt.mp hjj
  simp only [UInt8.toNat_toUInt64] at h
  exact hK _ (by rw [idx_toNat (by omega) (by omega)]; omega)

/-- Where the runtime puts what `executeBatch` reads, relative to the stack pointer `s.stackSp` when it starts (as
    `ExecuteLayout`, for a batch). -/
structure BatchLayout (s : SvmState) (views n : UInt64) (data : LeanSVM.ByteSlice) (progId : Ptr) : Prop where
  /-- The stack has room for the 456 + 2960 + 816 bytes the batch, its digest and the verifier call reserve. -/
  room : 4232 ≤ s.stackSp.toNat
  /-- The entrypoint takes at most `MAX_INPUT` = 72 accounts. -/
  inputs : n.toNat ≤ 72
  /-- The program id, in the input. -/
  progAbove : Above s.stackSp progId 32
  /-- The instruction data, in the input, with room past its end. -/
  dataAbove : s.stackSp.toNat ≤ data.ptr.toNat
  dataFits : data.ptr.toNat + data.len.toNat + 70000 < 2 ^ 64
  /-- The account views, in the entrypoint's frame above the current stack pointer. -/
  viewsAbove : ∀ j : UInt64, j < n → Above s.stackSp (views + j * 8) 8
  /-- Every account's key, in the input. -/
  keysAbove : ∀ j : UInt64, j < n → Above s.stackSp (AccountView.keyPtr (s.readU64 (views + j * 8))) 32
  /-- The authority's header and first data bytes, and the verifier's header, in the input. -/
  authAbove : Above s.stackSp (s.readU64 views) 98
  verAbove : Above s.stackSp (s.readU64 (views + (n - 1) * 8)) 40
  /-- The authority's prepared key, in the input. -/
  storedKeyAbove : Above s.stackSp (AccountView.dataPtr (s.readU64 views) + PREPARED_OFFSET) 1024

/-- `batchDigest`'s inputs, out of the layout and the decoded table. -/
theorem batchDI_of {views n : UInt64} {data : LeanSVM.ByteSlice} {progId : Ptr} {s s2 : SvmState}
    (hL : BatchLayout s views n data progId) (hn2 : 2 ≤ n.toNat)
    (hk1 : 1 ≤ (s.readU8 (data.ptr + (16 + SIG_LEN))).toNat) (hk8 : (s.readU8 (data.ptr + (16 + SIG_LEN))).toNat ≤ 8)
    (hlen : 683 ≤ data.len.toNat) (hS2 : SameAbove s.stackSp s s2) (hsp2 : s2.stackSp = s.stackSp - 456)
    (hDD : DecodedFrom s2 s (s.stackSp - 456 + 72) data.ptr data.len (n - 1) (16 + SIG_LEN + 1) 1 0
      (s.readU8 (data.ptr + (16 + SIG_LEN))).toNat) :
    BatchDigestInputs s2 s2.stackSp (s.stackSp - 456 + 40) progId (s.readU64 views) data.ptr (s.stackSp - 456 + 72) views
      (s.readU8 (data.ptr + (16 + SIG_LEN))).toUInt64 := by
  have hroom := hL.room; have hin := hL.inputs; have hd1 := hL.dataAbove; have hdf := hL.dataFits
  have hspl := s.stackSp.toNat_lt
  have h456 : (s.stackSp - 456).toNat = s.stackSp.toNat - 456 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have : (456 : UInt64).toNat = 456 := rfl; omega))]; rfl
  have hit : (s.stackSp - 456 + 72).toNat = s.stackSp.toNat - 384 := by
    rw [u64_add_toNat_noWrap (by rw [h456]; have : (72 : UInt64).toNat = 72 := rfl; omega), h456]
    have : (72 : UInt64).toNat = 72 := rfl; omega
  have hout : (s.stackSp - 456 + 40).toNat = s.stackSp.toNat - 416 := by
    rw [u64_add_toNat_noWrap (by rw [h456]; have : (40 : UInt64).toNat = 40 := rfl; omega), h456]
    have : (40 : UInt64).toNat = 40 := rfl; omega
  have hN : (n - 1).toNat = n.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; rfl
  have hle : (s2.stackSp).toNat ≤ s.stackSp.toNat := by rw [hsp2, h456]; omega
  have hsp2n : s2.stackSp.toNat = s.stackSp.toNat - 456 := by rw [hsp2, h456]
  have hV : ∀ idx : UInt64, idx.toNat < (n - 1).toNat → Above s2.stackSp (views + idx * 8) 8 := fun idx h =>
    above_weaken (hL.viewsAbove idx (UInt64.lt_iff_toNat_lt.mpr (by omega))) hle
  have hK : ∀ idx : UInt64, idx.toNat < (n - 1).toNat →
      Above s2.stackSp (AccountView.keyPtr (s2.readU64 (views + idx * 8))) 32 := fun idx h => by
    have hi : idx < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    rw [readU64_of_sameAbove hS2 (hL.viewsAbove idx hi)]
    exact above_weaken (hL.keysAbove idx hi) hle
  have hD : Above s2.stackSp data.ptr data.len.toNat := ⟨by omega, by omega⟩
  have hk : ((s.readU8 (data.ptr + (16 + SIG_LEN))).toUInt64).toNat = (s.readU8 (data.ptr + (16 + SIG_LEN))).toNat := by
    simp
  refine ⟨by omega, above_weaken hL.progAbove hle, above_weaken (above_off (c := 8) hL.authAbove (by decide)) hle,
    ⟨by omega, by omega⟩, ⟨by rw [hout]; omega, by rw [hout]; omega⟩, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · have hj' := UInt64.lt_iff_toNat_lt.mp hj; rw [hk] at hj'
    obtain ⟨c, nx, hA⟩ := decoded_at _ _ _ 0 j (by simp; omega) (by simp) (by simp; omega) hDD
    have hm : (48 * j).toNat = 48 * j.toNat := by
      rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl]; exact Nat.mod_eq_of_lt (by omega)
    exact itemReads_of (by omega) hA ⟨by rw [u64_add_toNat_noWrap (by omega), hm, hit]; omega,
      by rw [u64_add_toNat_noWrap (by omega), hm, hit]; omega⟩ hV
  · have hj' := UInt64.lt_iff_toNat_lt.mp hj; rw [hk] at hj'
    obtain ⟨c, nx, hA⟩ := decoded_at _ _ _ 0 j (by simp; omega) (by simp) (by simp; omega) hDD
    exact itemBytes_of (by omega) hA hD hK
  · have := entries_bound (by omega) _ _ _ 0 (by simp; omega) hDD
    rw [hk]; simp at this; omega

/-- The message a batch's signature covers, as the instruction data spells it out (the Rust guard's `batch_digest`
    input): the batch domain, guard, authority, nonce, expiry, item count, then per item its target, accounts and
    flags, data length and data. -/
def batchSignedMessage (s : SvmState) (progId authority : UInt64) (data : LeanSVM.ByteSlice) (views : UInt64) :
    List UInt8 :=
  BATCH_DOMAIN ++ s.readBytes progId 32 ++ s.readBytes (AccountView.keyPtr authority) 32 ++ s.readBytes data.ptr 8
    ++ s.readBytes (data.ptr + 8) 8 ++ s.readBytes (data.ptr + (16 + SIG_LEN)) 1
    ++ dataItemsBytes s s data.ptr views (16 + SIG_LEN + 1) 1 (s.readU8 (data.ptr + (16 + SIG_LEN))).toNat

/-- What `batchDigest` hashed, in the state it ran, is `batchSignedMessage` over memory as `executeBatch` found it. -/
theorem batchMsg_eq {views n : UInt64} {data : LeanSVM.ByteSlice} {progId : Ptr} {s s2 : SvmState}
    (hL : BatchLayout s views n data progId) (hn2 : 2 ≤ n.toNat)
    (hk8 : (s.readU8 (data.ptr + (16 + SIG_LEN))).toNat ≤ 8) (hlen : 683 ≤ data.len.toNat)
    (hS2 : SameAbove s.stackSp s s2)
    (hDD : DecodedFrom s2 s (s.stackSp - 456 + 72) data.ptr data.len (n - 1) (16 + SIG_LEN + 1) 1 0
      (s.readU8 (data.ptr + (16 + SIG_LEN))).toNat) :
    batchMessage s2 progId (s.readU64 views) data.ptr (s.stackSp - 456 + 72) views
      (s.readU8 (data.ptr + (16 + SIG_LEN))).toUInt64 = batchSignedMessage s progId (s.readU64 views) data views := by
  have hin := hL.inputs; have hd1 := hL.dataAbove; have hdf := hL.dataFits
  have hN : (n - 1).toNat = n.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; rfl
  have hD : Above s.stackSp data.ptr data.len.toNat := ⟨hd1, by omega⟩
  have hv : ∀ idx : UInt64, idx.toNat < (n - 1).toNat → s2.readU64 (views + idx * 8) = s.readU64 (views + idx * 8) :=
    fun idx h => readU64_of_sameAbove hS2 (hL.viewsAbove idx (UInt64.lt_iff_toNat_lt.mpr (by omega)))
  have hK : ∀ idx : UInt64, idx.toNat < (n - 1).toNat →
      Above s.stackSp (AccountView.keyPtr (s2.readU64 (views + idx * 8))) 32 := fun idx h => by
    rw [hv idx h]; exact hL.keysAbove idx (UInt64.lt_iff_toNat_lt.mpr (by omega))
  have hk : ((s.readU8 (data.ptr + (16 + SIG_LEN))).toUInt64).toNat = (s.readU8 (data.ptr + (16 + SIG_LEN))).toNat := by
    simp
  have hB := batchItemsBytes_congr (lo := s.stackSp) (i := 0) (k := (s.readU8 (data.ptr + (16 + SIG_LEN))).toUInt64)
    (s0 := s2) (items := s.stackSp - 456 + 72) (views := views) hS2 (fun j _ hj => by
      have hj' := UInt64.lt_iff_toNat_lt.mp hj; rw [hk] at hj'
      obtain ⟨c, nx, hA⟩ := decoded_at _ _ _ 0 j (by simp; omega) (by simp) (by simp; omega) hDD
      exact itemBytes_of (by omega) hA hD hK)
  simp only [hk, show (0 : UInt64).toNat = 0 from rfl, Nat.sub_zero] at hB
  have hI := batchItems_of_decoded (u := s) (views := views) (by omega) hv _ _ _ 0 hDD
  simp only [batchMessage, batchSignedMessage, hk, hB, hI,
    readBytes_of_sameAbove hS2 hL.progAbove,
    readBytes_of_sameAbove hS2 (show Above s.stackSp (AccountView.keyPtr (s.readU64 views)) 32 from
      above_off hL.authAbove (by decide)),
    readBytes_of_sameAbove hS2 (show Above s.stackSp data.ptr 8 from ⟨hd1, by omega⟩),
    readBytes_of_sameAbove hS2 (above_off (c := 8) (m := 8) hD (by simp; omega)),
    readBytes_of_sameAbove hS2 (above_off (c := 16 + SIG_LEN) (m := 1) hD (by simp [SIG_LEN]; omega))]

/-- A successful `executeBatch` called the program at `VERIFIER`, and it returned success, on a `Verify` instruction
    whose account is the authority, at the offset of its stored key, with SHA-256 of `batchSignedMessage` (over memory
    as it was) as the digest and the instruction's signature bytes. -/
theorem executeBatch_verified {views n : UInt64} {data : LeanSVM.ByteSlice} {progId : Ptr} {s s' : SvmState}
    (hL : BatchLayout s views n data progId) (h : executeBatch views n data progId s = .ok () s') :
    ∃ (mem : UInt64 → UInt8) (inv : CpiInvocation) (info : CpiAccountInfo),
      (s.cpiHandler mem inv).1 = 0 ∧ memPubkey mem inv.progKeyPtr = VERIFIER ∧
      inv.dataLen = 703 ∧ mem inv.dataPtr = 0 ∧
      (memReadU32 mem (inv.dataPtr + 1)).toUInt64 = PREPARED_OFFSET ∧
      inv.infos = [info] ∧ info.keyPtr = AccountView.keyPtr (s.readU64 views) ∧
      memBytes mem (info.dataPtr + PREPARED_OFFSET) 1024 =
        s.readBytes (AccountView.dataPtr (s.readU64 views) + PREPARED_OFFSET) 1024 ∧
      memBytes mem (inv.dataPtr + 5) 32 = Sha256.hash (batchSignedMessage s progId (s.readU64 views) data views) ∧
      memBytes mem (inv.dataPtr + 37) 666 = s.readBytes (data.ptr + 16) 666 := by
  have hroom := hL.room; have hin := hL.inputs; have hd1 := hL.dataAbove; have hdf := hL.dataFits
  have hspl := s.stackSp.toNat_lt
  have hchk := executeBatch_checked (by omega) hL.authAbove hL.verAbove ⟨hd1, by omega⟩ h
  unfold executeBatch at h
  simp only [bind_ok_iff, require_ok_iff, stackAlloc_ok_iff, loadU64_ok_iff, loadU8_ok_iff, pubkeyEq_ok_iff,
    viewAt, isWritable_ok_iff, isExecutable_ok_iff, keyIs_ok_iff, isVerifier, rawLoadU64_ok_iff,
    rawLoadU8_ok_iff, AccountView.dataLen, AccountView.readDataU8, AccountView.readDataU64,
    and_assoc, exists_and_left, exists_eq_left, exists_const, MAX_BATCH, UInt64.reduceMul, UInt64.reduceAdd,
    UInt64.reduceAnd] at h
  simp only [readU8_stackSp, readU64_stackSp, readPubkey_stackSp, UInt64.add_zero] at h
  obtain ⟨hN2, -, -, hLen, hK, r, s1, hDec, -, -, -, -, c, s2, hClock, hc, -, -, _, s3, hCheck, _, s4, hDig, _, s5,
    hVer, -⟩ := h
  have e3 := checkBatchLoop_pure _ _ _ _ _ _ s2 _ s3 hCheck; subst s3
  have hn2 : 2 ≤ n.toNat := by have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN2); simpa using this
  have hlen : 683 ≤ data.len.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLen); simp [SIG_LEN] at this; omega
  simp only [Bool.and_eq_true] at hK
  have hk1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hK.1)
  have hk8 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hK.2)
  simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat] at hk1 hk8
  have h456 : (s.stackSp - 456).toNat = s.stackSp.toNat - 456 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have : (456 : UInt64).toNat = 456 := rfl; omega))]; rfl
  have hitems : (s.stackSp - 456 + 72).toNat = s.stackSp.toNat - 384 := by
    rw [u64_add_toNat_noWrap (by rw [h456]; have : (72 : UInt64).toNat = 72 := rfl; omega), h456]
    have : (72 : UInt64).toNat = 72 := rfl; omega
  have hout : (s.stackSp - 456 + 40).toNat = s.stackSp.toNat - 416 := by
    rw [u64_add_toNat_noWrap (by rw [h456]; have : (40 : UInt64).toNat = 40 := rfl; omega), h456]
    have : (40 : UInt64).toNat = 40 := rfl; omega
  have hN : (n - 1).toNat = n.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; rfl
  have hk8' : ((s.readU8 (data.ptr + (16 + SIG_LEN))).toUInt64).toNat ≤ 8 := by simpa using hk8
  -- Decoding fills the item table from the data.
  obtain ⟨hDsp, hDcpi, -, -⟩ := decodeBatchLoop_frame hk8' (by rw [hitems]; omega) hDec
  obtain ⟨hDf, hDD1⟩ := decodeBatchLoop_content (s0 := s) (items := s.stackSp - 456 + 72) (dataPtr := data.ptr)
    (dataLen := data.len) (cursor := 16 + SIG_LEN + 1) (next := 1) (i := 0) (N := n - 1)
    hk8' (by rw [hitems]; omega) (by rw [hitems]; omega)
    (by omega) (by rw [hN]; omega) (by rw [hN]; have : (1 : UInt64).toNat = 1 := rfl; omega)
    (by have : (16 + SIG_LEN + 1 : UInt64).toNat = 683 := rfl; omega)
    (fun x _ => show ({ s with stackSp := s.stackSp - 456 } : SvmState).mem x = s.mem x from rfl) hDec
  simp only [UInt8.toNat_toUInt64, show (0 : UInt64).toNat = 0 from rfl, Nat.sub_zero] at hDD1
  have hS1 : SameAbove s.stackSp s s1 := fun x hx => hDf x (by right; rw [hitems]; omega)
  -- The clock read writes 40 bytes below the table.
  have hc0 : c = 0 := by simpa using hc
  subst hc0
  obtain ⟨hCsp, hCcpi, hCf⟩ := getClock_frame hClock (by rw [h456]; omega)
  have hS2 : SameAbove s.stackSp s s2 := fun x hx => by rw [hCf x (by right; rw [h456]; omega)]; exact hS1 x hx
  have hDD2 := decodedFrom_congr (t := s1) (t' := s2) (by rw [hitems]; omega)
    (fun x h1 h2 => hCf x (by right; rw [h456]; rw [hitems] at h1; omega)) _ _ _ 0 (by simp; omega) hDD1
  have hsp2 : s2.stackSp = s.stackSp - 456 := by rw [hCsp, hDsp]
  -- The digest, then the verifier call.
  obtain ⟨hHash, hBcpi, hBsp, hBf⟩ := batchDigest_ok (batchDI_of hL hn2 hk1 hk8 hlen hS2 hsp2 hDD2) hDig
  have hS4 : SameAbove s.stackSp s s4 := fun x hx => by
    rw [hBf x (by rw [hsp2, h456]; omega) (by unfold inSpanNat; rw [hout]; omega), hS2 x hx]
  have h4sp : s4.stackSp.toNat = s.stackSp.toNat - 3416 := by
    rw [hBsp, hsp2]; show (s.stackSp - 456 - 2960).toNat = _
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h456]; have : (2960 : UInt64).toNat = 2960 := rfl; omega)), h456]
    have : (2960 : UInt64).toNat = 2960 := rfl; omega
  have hsig : (data.ptr + 16).toNat = data.ptr.toNat + 16 :=
    u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)
  obtain ⟨mem, hH, hMf, hPK, -, -, -, -, -, hDP, hDL, ⟨info, hInf, hIK, hID⟩, hTag, hOff, hDigB, hSigB⟩ :=
    verifyCpi_ok (by omega) (Or.inr ⟨by rw [hout]; omega, by rw [hout]; omega⟩) (Or.inr ⟨by omega, by omega⟩) hVer
  have hB : (s4.stackSp - 816).toNat = s.stackSp.toNat - 4232 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have : (816 : UInt64).toNat = 816 := rfl; omega)), h4sp]
    have : (816 : UInt64).toNat = 816 := rfl; omega
  have hsee : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → mem x = s.mem x := fun x hx => by
    rw [hMf x (by unfold inSpanNat; omega), hS4 x hx]
  have hcpi : s4.cpiHandler = s.cpiHandler := by rw [hBcpi, hCcpi, hDcpi]
  refine ⟨mem, _, info, hcpi ▸ hH, ?_, hDL, ?_, ?_, hInf, hIK, ?_, ?_, ?_⟩
  · show memPubkey mem (memReadU64 mem (s4.stackSp - 816)) = _
    rw [hPK]
    have hk := hL.keysAbove (n - 1) (UInt64.lt_iff_toNat_lt.mpr (by rw [hN]; omega))
    rw [memPubkey_of_agree (s := s) (fun x h1 _ => hsee x (by have := hk.1; omega)) hk.2]
    exact hchk.verifier
  · show mem (memReadU64 mem (s4.stackSp - 816 + 24)) = 0
    rw [hDP]; exact hTag
  · show (memReadU32 mem (memReadU64 mem (s4.stackSp - 816 + 24) + 1)).toUInt64 = _
    rw [hDP, UInt64.add_assoc, show (112 : UInt64) + 1 = 113 from rfl, hOff, u32_roundtrip _ (by decide)]
  · rw [hID]
    have hk := hL.storedKeyAbove
    apply memBytes_of_copy
    intro k hk'
    have e : (AccountView.dataPtr (s.readU64 views) + PREPARED_OFFSET + k.toUInt64).toNat
        = (AccountView.dataPtr (s.readU64 views) + PREPARED_OFFSET).toNat + k := by
      rw [u64_add_toNat_noWrap (by rw [UInt64.toNat_ofNat']; have := hk.2; rw [Nat.mod_eq_of_lt (by omega)]; omega),
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hsee _ (by have := hk.1; omega)
  · show memBytes mem (memReadU64 mem (s4.stackSp - 816 + 24) + 5) 32 = _
    rw [hDP, UInt64.add_assoc, show (112 : UInt64) + 5 = 117 from rfl]
    rw [memBytes_of_copy (t := s4) (b := s.stackSp - 456 + 40) fun k hk => by
      have := hDigB k.toUInt64 (UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; simpa using hk))
      exact this]
    rw [hHash, batchMsg_eq hL hn2 hk8 hlen hS2 hDD2]
  · show memBytes mem (memReadU64 mem (s4.stackSp - 816 + 24) + 37) 666 = _
    rw [hDP, UInt64.add_assoc, show (112 : UInt64) + 37 = 149 from rfl]
    rw [memBytes_of_copy (t := s4) (b := data.ptr + 16) fun k hk => by
      have := hSigB k.toUInt64 (UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; simpa using hk))
      exact this]
    exact readBytes_of_sameAbove hS4 ⟨by omega, by omega⟩

/-- **The batch signature theorem.** If the verifier program is sound (`VerifierSound`), a successful `ExecuteBatch`
    carried a signature that `Accepts` with the key stored in the authority account, over SHA-256 of exactly
    `batchSignedMessage`: the guard, authority, nonce, expiry, item count and every item's target, accounts and flags,
    data length and data, as the instruction data held them. -/
theorem executeBatch_signed {Accepts : List UInt8 → List UInt8 → List UInt8 → Prop} {views n : UInt64}
    {data : LeanSVM.ByteSlice} {progId : Ptr} {s s' : SvmState}
    (hV : VerifierSound Accepts s.cpiHandler) (hL : BatchLayout s views n data progId)
    (h : executeBatch views n data progId s = .ok () s') :
    Accepts (s.readBytes (AccountView.dataPtr (s.readU64 views) + PREPARED_OFFSET) 1024)
      (Sha256.hash (batchSignedMessage s progId (s.readU64 views) data views)) (s.readBytes (data.ptr + 16) 666) := by
  obtain ⟨mem, inv, info, h0, hP, h703, hT, hOff, hI, -, hKey, hDig, hSig⟩ := executeBatch_verified hL h
  have := hV mem inv info hP h0 h703 hT hI
  rwa [hOff, hKey, hDig, hSig] at this

/-- A successful `ExecuteBatch` writes the stored nonce plus one into the authority before it runs any item: the items
    run from a state whose nonce cell holds the old nonce + 1. -/
theorem executeBatch_bumps_nonce {views n : UInt64} {data : LeanSVM.ByteSlice} {progId : Ptr} {s s' : SvmState}
    (hL : BatchLayout s views n data progId) (h : executeBatch views n data progId s = .ok () s') :
    ∃ s6 : SvmState,
      s6.readU64 (AccountView.dataPtr (s.readU64 views) + NONCE_OFFSET)
        = s.readU64 (AccountView.dataPtr (s.readU64 views) + NONCE_OFFSET) + 1 ∧
      invokeBatchLoop (s.stackSp - 456 + 72) views (s.readU64 views) 0 (s.readU8 (data.ptr + (16 + SIG_LEN))).toUInt64 s6
        = .ok () s' := by
  have hroom := hL.room; have hd1 := hL.dataAbove; have hdf := hL.dataFits
  have hspl := s.stackSp.toNat_lt
  have hchk := executeBatch_checked (by omega) hL.authAbove hL.verAbove ⟨hd1, by omega⟩ h
  unfold executeBatch at h
  simp only [bind_ok_iff, require_ok_iff, stackAlloc_ok_iff, loadU64_ok_iff, loadU8_ok_iff, pubkeyEq_ok_iff,
    viewAt, isWritable_ok_iff, isExecutable_ok_iff, keyIs_ok_iff, isVerifier, rawLoadU64_ok_iff,
    rawLoadU8_ok_iff, AccountView.dataLen, AccountView.readDataU8, AccountView.readDataU64,
    and_assoc, exists_and_left, exists_eq_left, exists_const, MAX_BATCH, UInt64.reduceMul, UInt64.reduceAdd,
    UInt64.reduceAnd] at h
  simp only [readU8_stackSp, readU64_stackSp, readPubkey_stackSp, UInt64.add_zero] at h
  obtain ⟨-, -, -, -, hK, r, s1, hDec, -, -, -, -, c, s2, hClock, hc, -, -, _, s3, hCheck, _, s4, hDig, _, s5,
    hVer, -, _, s6, hW, hLoop⟩ := h
  simp only [Bool.and_eq_true] at hK
  have hk8 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hK.2)
  simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat] at hk8
  have h456 : (s.stackSp - 456).toNat = s.stackSp.toNat - 456 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have : (456 : UInt64).toNat = 456 := rfl; omega))]; rfl
  have hitems : (s.stackSp - 456 + 72).toNat = s.stackSp.toNat - 384 := by
    rw [u64_add_toNat_noWrap (by rw [h456]; have : (72 : UInt64).toNat = 72 := rfl; omega), h456]
    have : (72 : UInt64).toNat = 72 := rfl; omega
  obtain ⟨-, -, -, hDf⟩ := decodeBatchLoop_frame (by simpa using hk8) (by rw [hitems]; omega) hDec
  have hn1 : s1.readU64 data.ptr = s.readU64 data.ptr :=
    readU64_of_sameAbove (fun x hx => hDf x (by right; rw [hitems]; omega)) ⟨hd1, by omega⟩
  simp only [AccountView.writeDataU64, rawStoreU64_ok_iff] at hW
  subst hW
  refine ⟨_, ?_, hLoop⟩
  have ecell : AccountView.dataPtr (s.readU64 views) + NONCE_OFFSET = s.readU64 views + (ABI.accDataOffset + NONCE_OFFSET) := by
    show s.readU64 views + 88 + 2 = s.readU64 views + (88 + 2); rw [UInt64.add_assoc]
  rw [ecell, SvmState.readU64_writeU64_same, hn1, hchk.nonce]

end FalconGuardLean.Proofs
