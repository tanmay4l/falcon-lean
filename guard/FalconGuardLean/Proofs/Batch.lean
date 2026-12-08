/-
  What a successful `ExecuteBatch` checked, on the guard's own `executeBatch`.
-/
import FalconGuardLean.Proofs.Signature

open LeanSVM LeanSVM.Verify FalconGuardLean.Guard

namespace FalconGuardLean.Proofs

/-- Decoding the batch writes only its table of 48-byte items, `[items + 48 i, items + 48 k)`. -/
theorem decodeBatchLoop_frame {items dataPtr dataLen cursor next i k n : UInt64} {r : UInt64 × UInt64} {s s' : SvmState}
    (hk : k.toNat ≤ 8) (hw : items.toNat + 48 * 8 < 2 ^ 64)
    (h : decodeBatchLoop items dataPtr dataLen cursor next i k n s = .ok r s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧ s'.slot = s.slot ∧
    ∀ x : UInt64, (x.toNat < items.toNat ∨ items.toNat + 48 * 8 ≤ x.toNat) → s'.mem x = s.mem x := by
  rw [decodeBatchLoop] at h
  by_cases hi : i < k
  · simp only [hi, ↓reduceDIte, bind_ok_iff, require_ok_iff, loadU8_ok_iff, loadU16_ok_iff, storeU64_ok_iff,
      and_assoc, exists_and_left, exists_eq_left] at h
    obtain ⟨-, -, -, _, _, _, _, _, _, _, _, _, hrest⟩ := h
    obtain ⟨hsp, hcpi, hslot, hf⟩ := decodeBatchLoop_frame hk hw hrest
    have hit : i.toNat < 8 := by have := UInt64.lt_iff_toNat_lt.mp hi; omega
    have hm : (48 * i).toNat = 48 * i.toNat := by
      rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl]; exact Nat.mod_eq_of_lt (by omega)
    have hit' : (items + 48 * i).toNat = items.toNat + 48 * i.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hm]
    have e : ∀ c : UInt64, c.toNat ≤ 40 → (items + 48 * i + c).toNat = items.toNat + 48 * i.toNat + c.toNat :=
      fun c hc => by rw [u64_add_toNat_noWrap (by omega), hit']
    have e8 := e 8 (by decide); have e16 := e 16 (by decide); have e24 := e 24 (by decide)
    have e32 := e 32 (by decide); have e40 := e 40 (by decide); have e0 := e 0 (by decide)
    simp only [UInt64.reduceToNat] at e0 e8 e16 e24 e32 e40
    refine ⟨hsp, hcpi, hslot, fun x hx => ?_⟩
    rw [hf x hx]
    rw [mem_write_out (by omega) (by omega), mem_write_out (by omega) (by omega), mem_write_out (by omega) (by omega),
      mem_write_out (by omega) (by omega), mem_write_out (by omega) (by omega), mem_write_out (by omega) (by omega)]
  · simp only [hi, ↓reduceDIte, pure_ok_iff] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
termination_by (k.toNat - i.toNat)
decreasing_by exact loop_dec ‹_›

theorem above_off {lo p c : UInt64} {n m : Nat} (h : Above lo p n) (hc : c.toNat + m ≤ n) : Above lo (p + c) m := by
  have e : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by have := h.2; omega)
  exact ⟨by have := h.1; omega, by have := h.2; omega⟩

theorem readU8_of_sameAbove {lo p : UInt64} {s t : SvmState} (h : SameAbove lo s t) (ha : Above lo p 1) :
    t.readU8 p = s.readU8 p := h p ha.1

theorem readPubkey_of_sameAbove {lo p : UInt64} {s t : SvmState} (h : SameAbove lo s t) (ha : Above lo p 32) :
    readPubkey t p = readPubkey s p := by
  unfold readPubkey
  rw [readU64_of_sameAbove h (show Above lo p 8 from ⟨ha.1, by have := ha.2; omega⟩),
    readU64_of_sameAbove h (above_off (c := 8) ha (by decide)), readU64_of_sameAbove h (above_off (c := 16) ha (by decide)),
    readU64_of_sameAbove h (above_off (c := 24) ha (by decide))]

/-- What a successful `ExecuteBatch` has checked, in the state it started from. -/
structure BatchChecked (s : SvmState) (views n : UInt64) (data : LeanSVM.ByteSlice) (progId : Ptr) : Prop where
  owner : readPubkey s (AccountView.ownerPtr (s.readU64 views)) = readPubkey s progId
  authorityWritable : s.readU8 (s.readU64 views + ABI.accIsWritableOffset) ≠ 0
  count : 1 ≤ (s.readU8 (data.ptr + (16 + SIG_LEN))).toNat ∧ (s.readU8 (data.ptr + (16 + SIG_LEN))).toNat ≤ 8
  verifier : readPubkey s (AccountView.keyPtr (s.readU64 (views + (n - 1) * 8))) = VERIFIER
  verifierExecutable : s.readU8 (s.readU64 (views + (n - 1) * 8) + ABI.accIsExecutableOffset) ≠ 0
  singleKey : s.readU64 (s.readU64 views + ABI.accDataLenOffset) = STATE_LEN
    ∧ s.readU8 (s.readU64 views + ABI.accDataOffset) = VERSION
  nonce : s.readU64 data.ptr = s.readU64 (s.readU64 views + (ABI.accDataOffset + NONCE_OFFSET))
  unexpired : s.slot ≤ s.readU64 (data.ptr + 8)

/-- A successful `executeBatch` checked all of `BatchChecked` against the state it started in. The authority's header
    and first data bytes, the verifier's key and the signed nonce and expiry lie above the stack (as the input does),
    and the stack has room for the 456 bytes of scratch it reserves first. -/
theorem executeBatch_checked {views n : UInt64} {data : LeanSVM.ByteSlice} {progId : Ptr} {s s' : SvmState}
    (hsp : 456 ≤ s.stackSp.toNat) (hAuth : Above s.stackSp (s.readU64 views) 98)
    (hVer : Above s.stackSp (s.readU64 (views + (n - 1) * 8)) 40) (hData : Above s.stackSp data.ptr 16)
    (h : executeBatch views n data progId s = .ok () s') : BatchChecked s views n data progId := by
  have hspl := s.stackSp.toNat_lt
  unfold executeBatch at h
  simp only [bind_ok_iff, require_ok_iff, stackAlloc_ok_iff, loadU64_ok_iff, loadU8_ok_iff, pubkeyEq_ok_iff,
    viewAt, isWritable_ok_iff, isExecutable_ok_iff, keyIs_ok_iff, isVerifier, rawLoadU64_ok_iff,
    rawLoadU8_ok_iff, AccountView.dataLen, AccountView.readDataU8, AccountView.readDataU64,
    and_assoc, exists_and_left, exists_eq_left, exists_const, MAX_BATCH, UInt64.reduceMul, UInt64.reduceAdd,
    UInt64.reduceAnd] at h
  simp only [readU8_stackSp, readU64_stackSp, readPubkey_stackSp, UInt64.add_zero] at h
  obtain ⟨-, hOwner, hW, -, hK, r, s1, hDec, -, hV, hVersion, hNonce, c, s2, hClock, hc, hExp, hOne, -⟩ := h
  have h456 : (s.stackSp - 456).toNat = s.stackSp.toNat - 456 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have : (456 : UInt64).toNat = 456 := rfl; omega))]
    rfl
  have hitems : (s.stackSp - 456 + 72).toNat = s.stackSp.toNat - 384 := by
    rw [u64_add_toNat_noWrap (by rw [h456]; have : (72 : UInt64).toNat = 72 := rfl; omega), h456]
    have : (72 : UInt64).toNat = 72 := rfl; omega
  simp only [Bool.and_eq_true] at hK
  have hk1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hK.1)
  have hk8 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hK.2)
  simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat] at hk1 hk8
  obtain ⟨-, -, hDslot, hDf⟩ := decodeBatchLoop_frame (by simpa using hk8) (by rw [hitems]; omega) hDec
  have hS1 : SameAbove s.stackSp s s1 := fun x hx => by rw [hDf x (by right; rw [hitems]; omega)]
  have hc0 : c = 0 := by simpa using hc
  subst hc0
  have hslot := getClock_ok hClock (by rw [UInt64.le_iff_toNat_le, h456]; simp; omega)
  rw [hslot, hDslot] at hExp
  have vx := above_off (c := ABI.accIsExecutableOffset) (m := 1) hVer (by decide)
  have vk : Above s.stackSp (AccountView.keyPtr (s.readU64 (views + (n - 1) * 8))) 32 := above_off hVer (by decide)
  have alen := above_off (c := ABI.accDataLenOffset) (m := 8) hAuth (by decide)
  have aver := above_off (c := ABI.accDataOffset) (m := 1) hAuth (by decide)
  have anon := above_off (c := ABI.accDataOffset + NONCE_OFFSET) (m := 8) hAuth (by decide)
  have dexp := above_off (c := 8) (m := 8) hData (by decide)
  have dnon : Above s.stackSp data.ptr 8 := ⟨hData.1, by have := hData.2; omega⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hV hVersion hNonce hOne
  obtain ⟨hVx, hVk⟩ := hV
  have hVk := of_decide_eq_true hVk
  rw [readU8_of_sameAbove hS1 vx] at hVx
  rw [readPubkey_of_sameAbove hS1 vk] at hVk
  rw [readU64_of_sameAbove hS1 alen, readU8_of_sameAbove hS1 aver] at hVersion
  rw [readU64_of_sameAbove hS1 dnon, readU64_of_sameAbove hS1 anon] at hNonce
  rw [readU8_of_sameAbove hS1 aver] at hOne
  rw [readU64_of_sameAbove hS1 dexp] at hExp
  refine ⟨of_decide_eq_true hOwner, by simpa using hW, ⟨hk1, hk8⟩, hVk, hVx, ?_, hNonce, ?_⟩
  · rcases hVersion with h1 | h2
    · exact h1
    · exact absurd (h2.2.symm.trans hOne) (by decide)
  · simpa using hExp

end FalconGuardLean.Proofs
