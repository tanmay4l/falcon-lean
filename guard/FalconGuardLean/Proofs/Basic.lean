/-
  Step lemmas for the guard's own read-only helpers, and the program keys it pins, for proofs about its handlers.
-/
import FalconGuardLean.Guard
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify FalconGuardLean.Guard

namespace FalconGuardLean.Proofs

theorem isWritable_ok_iff (acc : AccountView) (b : Bool) (s s' : SvmState) :
    AccountView.isWritable acc s = .ok b s' ↔ b = (s.readU8 (acc + ABI.accIsWritableOffset) != 0) ∧ s' = s := by
  unfold AccountView.isWritable; simp only [bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem isSigner_ok_iff (acc : AccountView) (b : Bool) (s s' : SvmState) :
    AccountView.isSigner acc s = .ok b s' ↔ b = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) ∧ s' = s := by
  unfold AccountView.isSigner; simp only [bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem isExecutable_ok_iff (acc : AccountView) (b : Bool) (s s' : SvmState) :
    AccountView.isExecutable acc s = .ok b s' ↔ b = (s.readU8 (acc + ABI.accIsExecutableOffset) != 0) ∧ s' = s := by
  unfold AccountView.isExecutable; simp only [bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩

@[simp] theorem readU8_stackSp (s : SvmState) (p a : UInt64) : ({ s with stackSp := p } : SvmState).readU8 a = s.readU8 a := rfl
@[simp] theorem readU64_stackSp (s : SvmState) (p a : UInt64) : ({ s with stackSp := p } : SvmState).readU64 a = s.readU64 a := rfl
@[simp] theorem readPubkey_stackSp (s : SvmState) (p a : UInt64) : readPubkey ({ s with stackSp := p } : SvmState) a = readPubkey s a := rfl

theorem getClock_ok {p : UInt64} {s s' : SvmState} (h : getClock p s = .ok 0 s') (hp : p ≤ 0xFFFFFFFFFFFFFFD7) :
    s'.readU64 p = s.slot := by
  by_cases h0 : p = 0
  · subst h0; have := (sysGetClock_spec 0 s).1 rfl; unfold getClock at h; rw [this] at h; cases h
  · obtain ⟨s2, h2, hslot, -⟩ := (sysGetClock_spec p s).2 h0 hp
    unfold getClock at h; rw [h2] at h; cases h; exact hslot

theorem pubkey_words (k : Pubkey) (a b c d : UInt64) :
    (k.w0 == a && k.w1 == b && k.w2 == c && k.w3 == d) = decide (k = ⟨a, b, c, d⟩) := by
  cases k; rename_i w0 w1 w2 w3
  by_cases h0 : w0 = a <;> by_cases h1 : w1 = b <;> by_cases h2 : w2 = c <;> by_cases h3 : w3 = d <;>
    simp [h0, h1, h2, h3]

theorem keyIs_ok_iff (p w0 w1 w2 w3 : UInt64) (b : Bool) (s s' : SvmState) :
    keyIs p w0 w1 w2 w3 s = .ok b s' ↔ b = decide (readPubkey s p = ⟨w0, w1, w2, w3⟩) ∧ s' = s := by
  rw [← pubkey_words]
  unfold keyIs readPubkey; simp only [bind_ok_iff, loadU64_ok_iff, pure_ok_iff, UInt64.add_zero]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩

/-! Program keys, as the guard pins them. -/
def PERCOLATOR : Pubkey := ⟨0x4eb8b5c7002ac566, 0x0a46b83bb174b400, 0x797ea5f2e77ad2c6, 0x631150892a29e780⟩
def LIMIT_MATCHER : Pubkey := ⟨0x70817ce2e71bffe3, 0xd66fe60775ee58d3, 0x8baf48058a4c20a1, 0x81449f8faac7e388⟩
def TOKEN : Pubkey := ⟨0x93a165d7e1f6dd06, 0xac79ebce46e1cbd9, 0x91375b5fed85b41c, 0xa900ff7e85f58c3a⟩
def TOKEN_2022 : Pubkey := ⟨0xde8f75eee1f6dd06, 0xdacd6ce4bc5d4218, 0x270db9834dfc1ab6, 0xfc8ba1d828f9bdfe⟩
def LOADER : Pubkey := ⟨0xb0a1884e91f6a802, 0x2bae63f73e1510e2, 0xd224c1163db9c200, 0x00008004107a53c0⟩
def SYSTEM : Pubkey := ⟨0, 0, 0, 0⟩
def VERIFIER : Pubkey := ⟨0x2e467fadd95ee850, 0x0b97eb2cddfeae4d, 0xf405ff6e2611f9b2, 0x20691acf44396ae3⟩

end FalconGuardLean.Proofs
