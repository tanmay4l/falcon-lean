/-
  What a successful call to the verifier means, proved about the guard's own `verifyCpi`.
-/
import FalconGuardLean.Proofs.Basic

open LeanSVM LeanSVM.Verify FalconGuardLean.Guard

namespace FalconGuardLean.Proofs

theorem memcpy_loop_fields (dst src len : UInt64) (i : Nat) (st : SvmState) :
    (sysMemcpy.loop dst src len i st).cpiHandler = st.cpiHandler ∧
    (sysMemcpy.loop dst src len i st).callerProgramId = st.callerProgramId ∧
    (sysMemcpy.loop dst src len i st).txDataAllocated = st.txDataAllocated ∧
    (sysMemcpy.loop dst src len i st).stackSp = st.stackSp := by
  induction i generalizing st with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih => exact ih _

/-- The copy loop after `i` steps: bytes `[len - i, len)` of `dst` hold those of `src`, everything else is as it was,
    when the two ranges are disjoint and neither wraps. -/
theorem memcpy_loop_mem (dst src len : UInt64) (hd : dst.toNat + len.toNat ≤ 2 ^ 64)
    (hs : src.toNat + len.toNat ≤ 2 ^ 64)
    (hdis : dst.toNat + len.toNat ≤ src.toNat ∨ src.toNat + len.toNat ≤ dst.toNat) :
    ∀ (i : Nat) (st : SvmState), i ≤ len.toNat → ∀ x : UInt64,
      (sysMemcpy.loop dst src len i st).mem x =
        if dst.toNat + (len.toNat - i) ≤ x.toNat ∧ x.toNat < dst.toNat + len.toNat
        then st.mem (src + (x - dst)) else st.mem x := by
  intro i
  induction i with
  | zero => intro st _ x; simp only [Nat.sub_zero]; rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    intro st hi x
    show (sysMemcpy.loop dst src len n _).mem x = _
    rw [ih _ (by omega) x]
    have hoff : ((len.toNat - (n + 1)).toUInt64).toNat = len.toNat - (n + 1) := by
      exact UInt64.toNat_ofNat_of_lt' (by have := len.toNat_lt; simp [UInt64.size]; omega)
    have hdo : (dst + (len.toNat - (n + 1)).toUInt64).toNat = dst.toNat + (len.toNat - (n + 1)) := by
      rw [UInt64.toNat_add, hoff]; exact Nat.mod_eq_of_lt (by omega)
    by_cases hin : dst.toNat + (len.toNat - n) ≤ x.toNat ∧ x.toNat < dst.toNat + len.toNat
    · rw [ite_eq_left hin, ite_eq_left (by omega)]
      have hsx : (src + (x - dst)).toNat = src.toNat + (x.toNat - dst.toNat) := by
        rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
        exact Nat.mod_eq_of_lt (by omega)
      show (if src + (x - dst) == _ then _ else _) = _
      rw [ite_eq_right]
      intro heq
      have := congrArg UInt64.toNat (beq_iff_eq.mp heq)
      omega
    · rw [ite_eq_right hin]
      show (if x == dst + (len.toNat - (n + 1)).toUInt64 then _ else _) = _
      by_cases hx : x = dst + (len.toNat - (n + 1)).toUInt64
      · have hxn := congrArg UInt64.toNat hx
        rw [hdo] at hxn
        rw [ite_eq_left (beq_iff_eq.mpr hx), ite_eq_left (by omega)]
        have : x - dst = (len.toNat - (n + 1)).toUInt64 := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hoff]; omega
        rw [this]; rfl
      · have hxn : x.toNat ≠ dst.toNat + (len.toNat - (n + 1)) := fun h => hx (UInt64.toNat_inj.mp (by rw [hdo]; exact h))
        rw [ite_eq_right (by simpa using hx), ite_eq_right (by omega)]

/-- A successful `memcpy` of `len` bytes (neither range wrapping): `dst` holds `src`'s bytes, nothing else in memory
    changed, nor any other part of the state. -/
theorem memcpy_ok {dst src len : UInt64} {s s' : SvmState} (h : memcpy dst src len s = .ok () s')
    (hd : dst.toNat + len.toNat ≤ 2 ^ 64) (hs : src.toNat + len.toNat ≤ 2 ^ 64) :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    s'.txDataAllocated = s.txDataAllocated ∧ s'.stackSp = s.stackSp ∧
    (∀ x : UInt64, ¬ (dst.toNat ≤ x.toNat ∧ x.toNat < dst.toNat + len.toNat) → s'.mem x = s.mem x) ∧
    (∀ k : UInt64, k.toNat < len.toNat → s'.mem (dst + k) = s.mem (src + k)) := by
  unfold memcpy sysMemcpy at h
  by_cases hc : (len != 0 && !(dst.toNat + len.toNat ≤ src.toNat || src.toNat + len.toNat ≤ dst.toNat)) = true
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; cases h
    have hdis : len.toNat = 0 ∨ dst.toNat + len.toNat ≤ src.toNat ∨ src.toNat + len.toNat ≤ dst.toNat := by
      by_cases h0 : len = 0
      · left; simp [h0]
      · right; simp [h0] at hc; omega
    obtain ⟨f1, f2, f3, f4⟩ := memcpy_loop_fields dst src len len.toNat s
    refine ⟨f1, f2, f3, f4, ?_, ?_⟩
    · intro x hx
      rcases hdis with h0 | hdis
      · have : ∀ st, sysMemcpy.loop dst src len len.toNat st = st := by rw [h0]; intro st; rfl
        rw [this]
      · rw [memcpy_loop_mem dst src len hd hs hdis _ s (Nat.le_refl _) x, ite_eq_right (by omega)]
    · intro k hk
      have hdis : dst.toNat + len.toNat ≤ src.toNat ∨ src.toNat + len.toNat ≤ dst.toNat := by omega
      have hdk : (dst + k).toNat = dst.toNat + k.toNat := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [memcpy_loop_mem dst src len hd hs hdis _ s (Nat.le_refl _) _, ite_eq_left (by omega)]
      have : dst + k - dst = k := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hdk]; omega
      rw [this]

/-- `sol_invoke_signed_c` returns 0 only when the program called returned 0 on the instruction it was given. -/
theorem invoke_ok_zero {ix inf n sp sl : UInt64} {st st' : SvmState} (h : sysInvokeSignedC ix inf n sp sl st = .ok 0 st') :
    (st.cpiHandler st.mem (decodeCpiInvocation st.mem ix inf n sp sl st.callerProgramId st.txDataAllocated)).1 = 0 := by
  unfold sysInvokeSignedC at h
  split at h
  · injection h with h1; exact absurd h1 (by decide)
  · dsimp only at h
    split at h
    · injection h with h1; exact absurd h1 (by decide)
    · split at h
      · injection h
      · rename_i hne; simpa using hne

/-- The steps of a successful `verifyCpi`, in order, with the 816-byte buffer at `s.stackSp - 816`. -/
theorem verifyCpi_steps {verifier keyAccount offset digestPtr sigPtr : UInt64} {s s' : SvmState}
    (h : verifyCpi verifier keyAccount offset digestPtr sigPtr s = .ok () s') :
    ∃ s2 s3 s6 s7 s8 s9 : SvmState,
      CPI.writeMeta (s.stackSp - 816 + 40) keyAccount 0 0 { s with stackSp := s.stackSp - 816 } = .ok () s2 ∧
      CPI.writeAccountInfo (s.stackSp - 816 + 56) keyAccount s2 = .ok () s3 ∧
      memcpy (s.stackSp - 816 + 117) digestPtr 32
        ((s3.writeU8 (s.stackSp - 816 + 112) 0).writeU32 (s.stackSp - 816 + 113) offset.toUInt32) = .ok () s6 ∧
      memcpy (s.stackSp - 816 + 149) sigPtr SIG_LEN s6 = .ok () s7 ∧
      CPI.writeInstruction (s.stackSp - 816) (AccountView.keyPtr verifier) (s.stackSp - 816 + 40) 1
        (s.stackSp - 816 + 112) (37 + SIG_LEN) s7 = .ok () s8 ∧
      sysInvokeSignedC (s.stackSp - 816) (s.stackSp - 816 + 56) 1 0 0 s8 = .ok 0 s9 := by
  unfold verifyCpi at h
  simp only [bind_ok_iff, stackAlloc_ok_iff, storeU8_ok_iff, storeU32_ok_iff, require_ok_iff, UInt64.reduceAdd,
    UInt64.reduceAnd, and_assoc, exists_and_left, exists_eq_left, exists_const, UInt64.add_assoc] at h
  obtain ⟨u2, s2, h2, u3, s3, h3, u6, s6, h6, u7, s7, h7, u8, s8, h8, rc, s9, h9, hrc, -⟩ := h
  cases u2; cases u3; cases u6; cases u7; cases u8
  have hrc0 : rc = 0 := by simpa using hrc
  subst hrc0
  exact ⟨s2, s3, s6, s7, s8, s9, h2, h3, h6, h7, h8, h9⟩

/-- Memory after the seven writes of `verifyCpi`, carried back to the write that last touched each byte. -/
theorem verifyCpi_frames {B : Nat} {m8 m7 m6 m5 m4 m3 m2 m0 : UInt64 → UInt8}
    (F8 : ∀ x : UInt64, ¬ (B ≤ x.toNat ∧ x.toNat < B + 40) → m8 x = m7 x)
    (F7 : ∀ x : UInt64, ¬ (B + 149 ≤ x.toNat ∧ x.toNat < B + 815) → m7 x = m6 x)
    (F6 : ∀ x : UInt64, ¬ (B + 117 ≤ x.toNat ∧ x.toNat < B + 149) → m6 x = m5 x)
    (F5 : ∀ x : UInt64, ¬ (B + 113 ≤ x.toNat ∧ x.toNat < B + 117) → m5 x = m4 x)
    (F4 : ∀ x : UInt64, x.toNat ≠ B + 112 → m4 x = m3 x)
    (F3 : ∀ x : UInt64, ¬ (B + 56 ≤ x.toNat ∧ x.toNat < B + 107) → m3 x = m2 x)
    (F2 : ∀ x : UInt64, ¬ (B + 40 ≤ x.toNat ∧ x.toNat < B + 50) → m2 x = m0 x) :
    (∀ x : UInt64, ¬ (B ≤ x.toNat ∧ x.toNat < B + 816) → m8 x = m0 x) ∧
    (∀ x : UInt64, B + 40 ≤ x.toNat → x.toNat < B + 56 → m8 x = m2 x) ∧
    (∀ x : UInt64, B + 56 ≤ x.toNat → x.toNat < B + 112 → m8 x = m3 x) ∧
    (∀ x : UInt64, x.toNat = B + 112 → m8 x = m4 x) ∧
    (∀ x : UInt64, B + 113 ≤ x.toNat → x.toNat < B + 117 → m8 x = m5 x) ∧
    (∀ x : UInt64, B + 117 ≤ x.toNat → x.toNat < B + 149 → m8 x = m6 x) ∧
    (∀ x : UInt64, B + 149 ≤ x.toNat → x.toNat < B + 815 → m8 x = m7 x) ∧
    (∀ x : UInt64, ¬ (B ≤ x.toNat ∧ x.toNat < B + 816) → m5 x = m0 x) ∧
    (∀ x : UInt64, ¬ (B ≤ x.toNat ∧ x.toNat < B + 816) → m6 x = m0 x) := by
  refine ⟨fun x hx => ?_, fun x h1 h2 => ?_, fun x h1 h2 => ?_, fun x h1 => ?_, fun x h1 h2 => ?_,
    fun x h1 h2 => ?_, fun x h1 h2 => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [F8 x (by omega), F7 x (by omega), F6 x (by omega), F5 x (by omega), F4 x (by omega), F3 x (by omega),
      F2 x (by omega)]
  · rw [F8 x (by omega), F7 x (by omega), F6 x (by omega), F5 x (by omega), F4 x (by omega), F3 x (by omega)]
  · rw [F8 x (by omega), F7 x (by omega), F6 x (by omega), F5 x (by omega), F4 x (by omega)]
  · rw [F8 x (by omega), F7 x (by omega), F6 x (by omega), F5 x (by omega)]
  · rw [F8 x (by omega), F7 x (by omega), F6 x (by omega)]
  · rw [F8 x (by omega), F7 x (by omega)]
  · rw [F8 x (by omega)]
  · rw [F5 x (by omega), F4 x (by omega), F3 x (by omega), F2 x (by omega)]
  · rw [F6 x (by omega), F5 x (by omega), F4 x (by omega), F3 x (by omega), F2 x (by omega)]

theorem add_toNat_of_le {b c : UInt64} (hb : b.toNat + 816 < 2 ^ 64) (hc : c.toNat ≤ 816) :
    (b + c).toNat = b.toNat + c.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)

theorem memReadU64_eq (s : SvmState) (a : UInt64) : memReadU64 s.mem a = s.readU64 a := rfl
theorem memReadU32_eq (s : SvmState) (a : UInt64) : memReadU32 s.mem a = s.readU32 a := rfl

/-- `k` bytes into a copy at `buf + c`, with the source `p` outside the buffer: the addresses as numbers. -/
theorem copy_addrs {buf p k c n : UInt64} (hb : buf.toNat + 816 < 2 ^ 64) (hc : c.toNat + n.toNat ≤ 816)
    (hk : k < n) (hp : p.toNat + n.toNat ≤ buf.toNat ∨ (buf.toNat + 816 ≤ p.toNat ∧ p.toNat + n.toNat ≤ 2 ^ 64)) :
    k.toNat < n.toNat ∧ (buf + c + k).toNat = buf.toNat + c.toNat + k.toNat ∧
      buf.toNat + c.toNat ≤ (buf + c + k).toNat ∧ (buf + c + k).toNat < buf.toNat + c.toNat + n.toNat ∧
      ¬ (buf.toNat ≤ (p + k).toNat ∧ (p + k).toNat < buf.toNat + 816) := by
  have hk' := UInt64.lt_iff_toNat_lt.mp hk
  have e1 : (buf + c + k).toNat = buf.toNat + c.toNat + k.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (a := buf.toNat + c.toNat) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have e2 : (p + k).toNat = p.toNat + k.toNat := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  omega

/-- A successful `verifyCpi`: the program it called (the verifier, whose key the caller has pinned) returned success
    on an instruction carrying, in the guard's 816-byte stack buffer, one read-only, non-signer account (the key
    account), the offset of the stored key, the 32 digest bytes and the 666 signature bytes, with every byte of memory
    outside that buffer as it was. `hsp`: the stack has room for the buffer. `hdig`, `hsig`: the digest and the
    signature lie outside it and do not wrap (at runtime the digest is in the caller's stack frame, above the stack
    pointer, and the signature in the instruction data). -/
theorem verifyCpi_ok {verifier keyAccount offset digestPtr sigPtr : UInt64} {s s' : SvmState}
    (hsp : 816 ≤ s.stackSp.toNat)
    (hdig : digestPtr.toNat + 32 ≤ s.stackSp.toNat - 816 ∨
      (s.stackSp.toNat ≤ digestPtr.toNat ∧ digestPtr.toNat + 32 ≤ 2 ^ 64))
    (hsig : sigPtr.toNat + 666 ≤ s.stackSp.toNat - 816 ∨
      (s.stackSp.toNat ≤ sigPtr.toNat ∧ sigPtr.toNat + 666 ≤ 2 ^ 64))
    (h : verifyCpi verifier keyAccount offset digestPtr sigPtr s = .ok () s') :
    ∃ mem : UInt64 → UInt8,
      (s.cpiHandler mem (decodeCpiInvocation mem (s.stackSp - 816) (s.stackSp - 816 + 56) 1 0 0 s.callerProgramId
        s.txDataAllocated)).1 = 0 ∧
      (∀ x : UInt64, ¬ inSpanNat (s.stackSp - 816) 816 x → mem x = s.mem x) ∧
      memReadU64 mem (s.stackSp - 816) = AccountView.keyPtr verifier ∧
      memReadU64 mem (s.stackSp - 816 + 8) = s.stackSp - 816 + 40 ∧
      memReadU64 mem (s.stackSp - 816 + 16) = 1 ∧
      memReadU64 mem (s.stackSp - 816 + 40) = AccountView.keyPtr keyAccount ∧
      mem (s.stackSp - 816 + 40 + 8) = 0 ∧ mem (s.stackSp - 816 + 40 + 9) = 0 ∧
      memReadU64 mem (s.stackSp - 816 + 24) = s.stackSp - 816 + 112 ∧
      memReadU64 mem (s.stackSp - 816 + 32) = 703 ∧
      (∃ info, (decodeCpiInvocation mem (s.stackSp - 816) (s.stackSp - 816 + 56) 1 0 0 s.callerProgramId
          s.txDataAllocated).infos = [info] ∧
        info.keyPtr = AccountView.keyPtr keyAccount ∧ info.dataPtr = AccountView.dataPtr keyAccount) ∧
      mem (s.stackSp - 816 + 112) = 0 ∧
      memReadU32 mem (s.stackSp - 816 + 113) = offset.toUInt32 ∧
      (∀ k : UInt64, k < 32 → mem (s.stackSp - 816 + 117 + k) = s.mem (digestPtr + k)) ∧
      (∀ k : UInt64, k < 666 → mem (s.stackSp - 816 + 149 + k) = s.mem (sigPtr + k)) := by
  obtain ⟨s2, s3, s6, s7, s8, s9, h2, h3, h6, h7, h8, h9⟩ := verifyCpi_steps h
  have hinv := invoke_ok_zero h9
  clear h9 h
  generalize hbuf : s.stackSp - 816 = buf at *
  have hB : buf.toNat = s.stackSp.toNat - 816 := by
    rw [← hbuf]; exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))
  have hb : buf.toNat + 816 < 2 ^ 64 := by have := s.stackSp.toNat_lt; omega
  replace hdig : digestPtr.toNat + (32 : UInt64).toNat ≤ buf.toNat ∨
      (buf.toNat + 816 ≤ digestPtr.toNat ∧ digestPtr.toNat + (32 : UInt64).toNat ≤ 2 ^ 64) := by
    rw [show (32 : UInt64).toNat = 32 from rfl]; omega
  replace hsig : sigPtr.toNat + SIG_LEN.toNat ≤ buf.toNat ∨
      (buf.toNat + 816 ≤ sigPtr.toNat ∧ sigPtr.toNat + SIG_LEN.toNat ≤ 2 ^ 64) := by
    rw [show SIG_LEN.toNat = 666 from rfl]; omega
  clear hB hbuf hsp
  have e40 : (buf + 40).toNat = buf.toNat + 40 := add_toNat_of_le hb (by decide)
  have e56 : (buf + 56).toNat = buf.toNat + 56 := add_toNat_of_le hb (by decide)
  have e112 : (buf + 112).toNat = buf.toNat + 112 := add_toNat_of_le hb (by decide)
  have e113 : (buf + 113).toNat = buf.toNat + 113 := add_toNat_of_le hb (by decide)
  have e117 : (buf + 117).toNat = buf.toNat + 117 := add_toNat_of_le hb (by decide)
  have e149 : (buf + 149).toNat = buf.toNat + 149 := add_toNat_of_le hb (by decide)
  obtain ⟨-, c2, p2, t2, k2, m28, m29, f2⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by rw [e40]; omega) h2
  obtain ⟨-, c3, p3, t3, k3, -, -, d3, -, -, -, f3⟩ := writeAccountInfo_ok_spec _ _ _ _ (by rw [e56]; omega) h3
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hS : SIG_LEN.toNat = 666 := rfl
  obtain ⟨c6, p6, t6, -, f6, v6⟩ := memcpy_ok h6 (by rw [e117, h32]; omega) (by omega)
  obtain ⟨c7, p7, t7, -, f7, v7⟩ := memcpy_ok h7 (by rw [e149, hS]; omega) (by omega)
  obtain ⟨-, c8, p8, t8, i0, i8, i16, i24, i32, f8⟩ := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) h8
  clear h2 h3 h6 h7 h8
  have hc : s8.cpiHandler = s.cpiHandler := by rw [c8, c7, c6]; exact c3.trans c2
  have hp : s8.callerProgramId = s.callerProgramId := by rw [p8, p7, p6]; exact p3.trans p2
  have ht : s8.txDataAllocated = s.txDataAllocated := by rw [t8, t7, t6]; exact t3.trans t2
  rw [hc, hp, ht] at hinv
  clear c2 c3 c6 c7 c8 p2 p3 p6 p7 p8 t2 t3 t6 t7 t8 hc hp ht
  obtain ⟨outside, to2, to3, to4, to5, to6, to7, out5, out6⟩ := verifyCpi_frames (m0 := s.mem) (B := buf.toNat)
    (fun x hx => f8 x (by unfold inSpanNat; omega)) (fun x hx => f7 x (by rw [e149, hS]; omega))
    (fun x hx => f6 x (by rw [e117, h32]; omega))
    (fun x hx => mem_writeU32_outside _ _ _ _ (by omega)
      (by unfold inSpan; rw [e113, show (4 : UInt64).toNat = 4 from rfl]; omega))
    (fun x hx => mem_writeU8_ne _ _ _ _ (fun h => hx (by rw [h, e112])))
    (fun x hx => f3 x (by unfold inSpanNat; rw [e56]; omega)) (fun x hx => f2 x (by unfold inSpanNat; rw [e40]; omega))
  clear f2 f3 f6 f7 f8
  have e408 : (buf + 40 + 8).toNat = buf.toNat + 48 := by
    rw [UInt64.toNat_add, e40, show (8 : UInt64).toNat = 8 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have e409 : (buf + 40 + 9).toNat = buf.toNat + 49 := by
    rw [UInt64.toNat_add, e40, show (9 : UInt64).toNat = 9 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have e5624 : (buf + 56 + 24).toNat = buf.toNat + 80 := by
    rw [UInt64.toNat_add, e56, show (24 : UInt64).toNat = 24 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨s8.mem, hinv, fun x hx => outside x (by unfold inSpanNat at hx; omega), ?_, ?_, ?_, ?_,
    (to2 _ (by omega) (by omega)).trans m28, (to2 _ (by omega) (by omega)).trans m29, ?_, ?_,
    ⟨_, rfl, ?_, ?_⟩, (to4 _ e112).trans (mem_writeU8_same _ _ _), ?_, ?_, ?_⟩
  · rw [memReadU64_eq]; exact i0
  · rw [memReadU64_eq]; exact i8
  · rw [memReadU64_eq]; exact i16
  · rw [memReadU64_eq]
    refine (readU64_eq_of_memEqRange (s1 := s8) (s2 := s2) (by omega) (fun x hx => ?_)).trans k2
    unfold inSpan at hx; rw [e40, show (8 : UInt64).toNat = 8 from rfl] at hx
    exact to2 x (by omega) (by omega)
  · rw [memReadU64_eq]; exact i24
  · rw [memReadU64_eq, i32]; rfl
  · show memReadU64 s8.mem (buf + 56) = _
    rw [memReadU64_eq]
    refine (readU64_eq_of_memEqRange (s1 := s8) (s2 := s3) (by omega) (fun x hx => ?_)).trans k3
    unfold inSpan at hx; rw [e56, show (8 : UInt64).toNat = 8 from rfl] at hx
    exact to3 x (by omega) (by omega)
  · show memReadU64 s8.mem (buf + 56 + 24) = _
    rw [memReadU64_eq]
    refine (readU64_eq_of_memEqRange (s1 := s8) (s2 := s3) (by omega) (fun x hx => ?_)).trans d3
    unfold inSpan at hx; rw [e5624, show (8 : UInt64).toNat = 8 from rfl] at hx
    exact to3 x (by omega) (by omega)
  · rw [memReadU32_eq]
    refine (readU32_eq_of_memEqRange (s1 := s8) (by omega) (fun x hx => ?_)).trans
      (readU32_writeU32_same (s3.writeU8 (buf + 112) 0) (buf + 113) offset.toUInt32)
    unfold inSpan at hx; rw [e113, show (4 : UInt64).toNat = 4 from rfl] at hx
    exact to5 x (by omega) (by omega)
  · intro k hk
    obtain ⟨hk', ea, l1, l2, hout⟩ := copy_addrs (c := 117) hb (by decide) hk hdig
    have : (117 : UInt64).toNat = 117 := rfl
    exact (to6 _ (by omega) (by omega)).trans ((v6 k hk').trans (out5 _ hout))
  · intro k hk
    obtain ⟨hk', ea, l1, l2, hout⟩ := copy_addrs (c := 149) (n := SIG_LEN) hb (by decide) hk hsig
    have : (149 : UInt64).toNat = 149 := rfl
    exact (to7 _ (by omega) (by omega)).trans ((v7 k hk').trans (out6 _ hout))


/-- `verifyCpi_ok`'s hypotheses hold where the guard runs: stack pointer below `0x200001000`, the digest in the
    caller's frame above it, the signature in the input region from `0x400000000`. -/
example (sp dig sig : Nat) (hsp : sp = 0x200001000 - 648) (hd : sp ≤ dig ∧ dig ≤ 0x200001000 - 32)
    (hs : 0x400000000 ≤ sig ∧ sig ≤ 0x400000000 + 10 * 1024 * 1024) :
    816 ≤ sp ∧ (dig + 32 ≤ sp - 816 ∨ (sp ≤ dig ∧ dig + 32 ≤ 2 ^ 64)) ∧
      (sig + 666 ≤ sp - 816 ∨ (sp ≤ sig ∧ sig + 666 ≤ 2 ^ 64)) := by
  omega

end FalconGuardLean.Proofs
