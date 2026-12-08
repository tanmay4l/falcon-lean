/-
  The guard's read-only code never changes the state: the allowlist and its per-account checks.
-/
import FalconGuardLean.Proofs.Basic

open LeanSVM LeanSVM.Verify FalconGuardLean.Guard

namespace FalconGuardLean.Proofs

theorem keyIs_pure (p w0 w1 w2 w3 : UInt64) : PureM (keyIs p w0 w1 w2 w3) := by
  intro s b s' h; exact ((keyIs_ok_iff ..).mp h).2

theorem viewAt_pure (views i : UInt64) : PureM (viewAt views i) := PureM.loadU64 _ _

/-- Close `PureM` goals built from read-only primitives with `bind`, `if` and `return`. -/
macro "pure_m" : tactic => `(tactic| repeat' (with_reducible first
  | intro _
  | apply PureM.bind | apply PureM.dite | apply PureM.ite | apply PureM.cond
  | exact PureM.pure _ | exact PureM.solanaPure _ | exact PureM.fail _ | exact PureM.require _ _
  | exact PureM.loadU8 _ _ | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _
  | exact PureM.rawLoadU8 _ | exact PureM.rawLoadU64 _ | exact PureM.pubkeyEq _ _
  | exact PureM.isSigner _ | exact PureM.isWritable _ | exact PureM.isExecutable _
  | exact PureM.dataLen _ | exact PureM.readDataU8 _ _ | exact PureM.readDataU32 _ _ | exact PureM.readDataU64 _ _
  | exact keyIs_pure _ _ _ _ _ | exact viewAt_pure _ _))


/-- Each loop step moves its index one closer to its bound. -/
theorem loop_dec {i n : UInt64} (h : i < n) : n.toNat - (i + 1).toNat < n.toNat - i.toNat := by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

theorem authorityIndexLoop_pure (views base authority i count : UInt64) :
    PureM (authorityIndexLoop views base authority i count) := by
  rw [authorityIndexLoop]; pure_m; exact authorityIndexLoop_pure _ _ _ _ _
termination_by (count.toNat - i.toNat)
decreasing_by exact loop_dec ‹_›

theorem noEarlierLoop_pure (views base key j i : UInt64) : PureM (noEarlierLoop views base key j i) := by
  rw [noEarlierLoop]; pure_m; exact noEarlierLoop_pure _ _ _ _ _
termination_by (i.toNat - j.toNat)
decreasing_by exact loop_dec ‹_›

theorem metaChecksLoop_pure (views base authority target flagsPtr i count : UInt64) :
    PureM (metaChecksLoop views base authority target flagsPtr i count) := by
  rw [metaChecksLoop]; pure_m
  all_goals first | exact noEarlierLoop_pure _ _ _ _ _ | exact metaChecksLoop_pure _ _ _ _ _ _ _
termination_by (count.toNat - i.toNat)
decreasing_by all_goals exact loop_dec ‹_›

theorem portfolioOwnedBy_pure (acc authority : AccountView) : PureM (portfolioOwnedBy acc authority) := by
  unfold portfolioOwnedBy isPercolator; pure_m

theorem allowed_pure (views base authority target flagsPtr payloadPtr payloadLen count authIndex : UInt64)
    (progId : Ptr) : PureM (allowed views base authority target flagsPtr payloadPtr payloadLen count authIndex progId) := by
  unfold allowed isToken isToken2022 isLoader isSystem isLimitMatcher isAmmLp; pure_m
  all_goals exact portfolioOwnedBy_pure _ _

/-- The allowlist and per-account checks only read. -/
theorem checkInstruction_pure (views base authority target flagsPtr payloadPtr payloadLen count : UInt64)
    (progId : Ptr) : PureM (checkInstruction views base authority target flagsPtr payloadPtr payloadLen count progId) := by
  unfold checkInstruction; pure_m
  · exact authorityIndexLoop_pure _ _ _ _ _
  · exact allowed_pure _ _ _ _ _ _ _ _ _ _
  · exact metaChecksLoop_pure _ _ _ _ _ _ _

theorem requiresQuorum_pure (target payloadPtr : Ptr) : PureM (requiresQuorum target payloadPtr) := by
  unfold requiresQuorum isPercolator isLimitMatcher; pure_m
