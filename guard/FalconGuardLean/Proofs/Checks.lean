/-
  What a successful `Execute`, `Stage` or `Approve` has checked, proved about the guard's own `executeOne` (the code
  lean-svm compiles), for every input and every program the guard may call.
-/
import FalconGuardLean.Proofs.Basic

open LeanSVM LeanSVM.Verify FalconGuardLean.Guard

namespace FalconGuardLean.Proofs

/-- What a successful `Execute`, `Stage` or `Approve` has checked, in the state it started from. -/
structure ExecuteChecked (s : SvmState) (views n : UInt64) (data : LeanSVM.ByteSlice) (progId : Ptr) (sa : UInt64) :
    Prop where
  owner : readPubkey s (AccountView.ownerPtr (s.readU64 views)) = readPubkey s progId
  authorityWritable : s.readU8 (s.readU64 views + ABI.accIsWritableOffset) ≠ 0
  targetReadOnly : s.readU8 (s.readU64 (views + 8) + ABI.accIsWritableOffset) = 0
  targetNotSigner : s.readU8 (s.readU64 (views + 8) + ABI.accIsSignerOffset) = 0
  targetExecutable : s.readU8 (s.readU64 (views + 8) + ABI.accIsExecutableOffset) ≠ 0
  targetKnown : readPubkey s (AccountView.keyPtr (s.readU64 (views + 8))) ∈
    [readPubkey s progId, PERCOLATOR, LIMIT_MATCHER, TOKEN, TOKEN_2022, SYSTEM, LOADER]
  verifier : readPubkey s (AccountView.keyPtr (s.readU64 (views + (n - 1) * 8))) = VERIFIER
  verifierExecutable : s.readU8 (s.readU64 (views + (n - 1) * 8) + ABI.accIsExecutableOffset) ≠ 0
  layout : (s.readU64 (s.readU64 views + ABI.accDataLenOffset) = STATE_LEN
      ∧ s.readU8 (s.readU64 views + ABI.accDataOffset) = VERSION)
    ∨ (s.readU64 (s.readU64 views + ABI.accDataLenOffset) = QUORUM_STATE_LEN
      ∧ s.readU8 (s.readU64 views + ABI.accDataOffset) = QUORUM_VERSION)
  nonce : s.readU64 data.ptr = s.readU64 (s.readU64 views + (ABI.accDataOffset + NONCE_OFFSET))
  unexpired : s.slot ≤ s.readU64 (data.ptr + 8)
  upgradeNeedsQuorum : readPubkey s (AccountView.keyPtr (s.readU64 (views + 8))) = LOADER →
    s.readU8 (s.readU64 views + ABI.accDataOffset) = QUORUM_VERSION
  singleKeyExecutesOnly : s.readU8 (s.readU64 views + ABI.accDataOffset) ≠ QUORUM_VERSION → sa = 0
  quorumNotLocal : s.readU8 (s.readU64 views + ABI.accDataOffset) = QUORUM_VERSION →
    readPubkey s (AccountView.keyPtr (s.readU64 (views + 8))) ≠ readPubkey s progId

/-- A successful `executeOne` (`Execute`, `Stage` or `Approve`) has checked all of `ExecuteChecked` against the state
    it started in: whatever the instruction data, accounts and the programs it calls. `hsp`: the stack has room for
    the 72 bytes of scratch it reserves first (at runtime the stack starts at `0x200001000`). -/
theorem executeOne_checked {views n : UInt64} {data : LeanSVM.ByteSlice} {progId : Ptr} {sa m : UInt64}
    {s s' : SvmState} (hsp : 72 ≤ s.stackSp.toNat) (h : executeOne views n data progId sa m s = .ok () s') :
    ExecuteChecked s views n data progId sa := by
  unfold executeOne at h
  simp only [bind_ok_iff, require_ok_iff, stackAlloc_ok_iff, loadU64_ok_iff, loadU8_ok_iff, pubkeyEq_ok_iff,
    viewAt, isWritable_ok_iff, isSigner_ok_iff, isExecutable_ok_iff, keyIs_ok_iff, isPercolator, isLimitMatcher,
    isToken, isToken2022, isSystem, isLoader, isVerifier, rawLoadU64_ok_iff, rawLoadU8_ok_iff,
    AccountView.dataLen, AccountView.readDataU8, AccountView.readDataU64,
    and_assoc, exists_and_left, exists_eq_left, exists_const] at h
  simp only [readU8_stackSp, readU64_stackSp, readPubkey_stackSp, beq_iff_eq, decide_eq_true_eq, UInt64.reduceMul,
    UInt64.reduceAdd, UInt64.reduceAnd, UInt64.add_zero, UInt64.zero_mul] at h
  obtain ⟨-, hOwner, hFlags, hKnown, hVer, -, -, hVersion, hNonce, a, s1, hClock, rfl, hExp, hLdr, prot, s2, -, hTable, -, -⟩ := h
  have hp : s.stackSp - 72 ≤ 0xFFFFFFFFFFFFFFD7 := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simpa using hsp)]
    have := s.stackSp.toNat_lt; simp; omega
  have hslot := getClock_ok hClock hp
  simp only [hslot] at hExp
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, bne_eq_false_iff_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_and, Bool.not_not] at hFlags hKnown hVer hVersion hLdr hTable
  obtain ⟨⟨hw, hro⟩, hns⟩ := hFlags
  refine ⟨hOwner, hw, hro, hns, hKnown.1, ?_, of_decide_eq_true hVer.2, hVer.1, hVersion, hNonce, hExp, ?_, ?_, ?_⟩
  · rcases hKnown.2 with (((((h | h) | h) | h) | h) | h) | h <;> have h := of_decide_eq_true h <;>
      simp [h, PERCOLATOR, LIMIT_MATCHER, TOKEN, TOKEN_2022, SYSTEM, LOADER]
  · intro hl; exact hLdr.resolve_left (fun h => of_decide_eq_false h hl)
  · intro hq; exact hTable.1.2.resolve_left hq
  · intro hq heq
    rcases hTable.1.1 with h | h
    · exact absurd (beq_iff_eq.mpr hq) (by simp [h])
    · exact of_decide_eq_false h heq

end FalconGuardLean.Proofs
