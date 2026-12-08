/-
  What the guard's steps after the signature check leave alone: the verifier call, the approval check, key
  replacement, clearing 2-of-3 approvals and a SOL transfer from the vault.
-/
import FalconGuardLean.Proofs.Signature

open LeanSVM LeanSVM.Verify FalconGuardLean.Guard

namespace FalconGuardLean.Proofs

/-! ### Approvals only read -/

theorem approvedBy_pure (state member digestPtr i : UInt64) : PureM (approvedBy state member digestPtr i) := by
  unfold approvedBy; pure_m

theorem approvedByAnother_pure (state member digestPtr : UInt64) : PureM (approvedByAnother state member digestPtr) := by
  unfold approvedByAnother; pure_m
  all_goals exact approvedBy_pure _ _ _ _

/-! ### memset -/

theorem memset_loop_fields (dst val len : UInt64) (i : Nat) (st : SvmState) :
    (sysMemset.loop dst val len i st).cpiHandler = st.cpiHandler ∧
    (sysMemset.loop dst val len i st).stackSp = st.stackSp := by
  induction i generalizing st with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => exact ih _

theorem memset_loop_out (dst val len : UInt64) (hd : dst.toNat + len.toNat ≤ 2 ^ 64) :
    ∀ (i : Nat) (st : SvmState), i ≤ len.toNat → ∀ x : UInt64,
      (x.toNat < dst.toNat ∨ dst.toNat + len.toNat ≤ x.toNat) → (sysMemset.loop dst val len i st).mem x = st.mem x := by
  intro i
  induction i with
  | zero => intro st _ x _; rfl
  | succ n ih =>
    intro st hi x hx
    show (sysMemset.loop dst val len n _).mem x = _
    rw [ih _ (by omega) x hx]
    have hoff : ((len.toNat - (n + 1)).toUInt64).toNat = len.toNat - (n + 1) := by
      exact UInt64.toNat_ofNat_of_lt' (by have := len.toNat_lt; simp [UInt64.size]; omega)
    have hdo : (dst + (len.toNat - (n + 1)).toUInt64).toNat = dst.toNat + (len.toNat - (n + 1)) := by
      rw [UInt64.toNat_add, hoff]; exact Nat.mod_eq_of_lt (by omega)
    show (if x == dst + (len.toNat - (n + 1)).toUInt64 then _ else _) = _
    rw [ite_eq_right]
    intro heq
    have := congrArg UInt64.toNat (beq_iff_eq.mp heq)
    omega

/-- A `memset` of `[dst, dst + len)` (not wrapping) leaves every other byte, the stack pointer and the CPI handler. -/
theorem memset_frame {dst val len : UInt64} {s s' : SvmState} (h : memset dst val len s = .ok () s')
    (hd : dst.toNat + len.toNat ≤ 2 ^ 64) :
    s'.cpiHandler = s.cpiHandler ∧ s'.stackSp = s.stackSp ∧
    ∀ x : UInt64, (x.toNat < dst.toNat ∨ dst.toNat + len.toNat ≤ x.toNat) → s'.mem x = s.mem x := by
  unfold memset sysMemset at h
  cases h
  obtain ⟨c, p⟩ := memset_loop_fields dst val len len.toNat s
  exact ⟨c, p, fun x hx => memset_loop_out dst val len hd _ s (Nat.le_refl _) x hx⟩

/-- Clearing a 2-of-3 account's approvals changes only `[state + 3146, state + 3269)`. -/
theorem clearApprovals_frame {state : UInt64} {s s' : SvmState}
    (h : memset (state + APPROVALS_OFFSET) 0 (3 * APPROVAL_LEN) s = .ok () s') (hw : state.toNat + 3269 < 2 ^ 64) :
    s'.cpiHandler = s.cpiHandler ∧ s'.stackSp = s.stackSp ∧
    ∀ x : UInt64, (x.toNat < state.toNat + 3146 ∨ state.toNat + 3269 ≤ x.toNat) → s'.mem x = s.mem x := by
  have e : (state + APPROVALS_OFFSET).toNat = state.toNat + 3146 := by
    have : (APPROVALS_OFFSET : UInt64).toNat = 3146 := rfl
    rw [UInt64.toNat_add, this]; exact Nat.mod_eq_of_lt (by omega)
  have l : (3 * APPROVAL_LEN : UInt64).toNat = 123 := rfl
  obtain ⟨c, p, f⟩ := memset_frame h (by rw [e, l]; omega)
  exact ⟨c, p, fun x hx => f x (by rw [e, l]; omega)⟩

/-! ### A call where no account is writable writes nothing -/

theorem dataIncrease_readonly (origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (hro : ∀ info, cpiMetaAllowsWrite origMem inv info = false) :
    ∀ infos : List CpiAccountInfo, cpiTotalDataIncrease origMem proposedMem inv infos = 0 := by
  intro infos
  induction infos with
  | nil => rfl
  | cons info rest ih => simp [cpiTotalDataIncrease, hro info, ih]

theorem windows_readonly (origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (hro : ∀ info, cpiMetaAllowsWrite origMem inv info = false) :
    ∀ infos : List CpiAccountInfo, infos.filterMap (cpiWriteWindowOf origMem proposedMem inv) = [] := by
  intro infos
  induction infos with
  | nil => rfl
  | cons info rest ih => simp [cpiWriteWindowOf, hro info, ih]

/-- A successful `sol_invoke_signed_c` in which no account meta lets the callee write (every account passed
    read-only) changes nothing in memory nor in the rest of the caller's state. -/
theorem invoke_readonly {ix inf n sp sl : UInt64} {st st' : SvmState} {rc : UInt64}
    (h : sysInvokeSignedC ix inf n sp sl st = .ok rc st')
    (hro : ∀ info, cpiMetaAllowsWrite st.mem
      (decodeCpiInvocation st.mem ix inf n sp sl st.callerProgramId st.txDataAllocated) info = false) :
    st' = st := by
  unfold sysInvokeSignedC at h
  split at h
  · cases h; rfl
  · dsimp only at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · rw [dataIncrease_readonly _ _ _ hro, UInt64.add_zero] at h
        split at h
        · cases h; rfl
        · cases h
          rw [windows_readonly _ _ _ hro]
          rfl

/-- `verifyCpi_steps`, keeping the final state: it is the state after the call. -/
theorem verifyCpi_steps_eq {verifier keyAccount offset digestPtr sigPtr : UInt64} {s s' : SvmState}
    (h : verifyCpi verifier keyAccount offset digestPtr sigPtr s = .ok () s') :
    ∃ s2 s3 s6 s7 s8 : SvmState,
      CPI.writeMeta (s.stackSp - 816 + 40) keyAccount 0 0 { s with stackSp := s.stackSp - 816 } = .ok () s2 ∧
      CPI.writeAccountInfo (s.stackSp - 816 + 56) keyAccount s2 = .ok () s3 ∧
      memcpy (s.stackSp - 816 + 117) digestPtr 32
        ((s3.writeU8 (s.stackSp - 816 + 112) 0).writeU32 (s.stackSp - 816 + 113) offset.toUInt32) = .ok () s6 ∧
      memcpy (s.stackSp - 816 + 149) sigPtr SIG_LEN s6 = .ok () s7 ∧
      CPI.writeInstruction (s.stackSp - 816) (AccountView.keyPtr verifier) (s.stackSp - 816 + 40) 1
        (s.stackSp - 816 + 112) (37 + SIG_LEN) s7 = .ok () s8 ∧
      sysInvokeSignedC (s.stackSp - 816) (s.stackSp - 816 + 56) 1 0 0 s8 = .ok 0 s' := by
  unfold verifyCpi at h
  simp only [bind_ok_iff, stackAlloc_ok_iff, storeU8_ok_iff, storeU32_ok_iff, require_ok_iff, UInt64.reduceAdd,
    UInt64.reduceAnd, and_assoc, exists_and_left, exists_eq_left, exists_const, UInt64.add_assoc] at h
  obtain ⟨u2, s2, h2, u3, s3, h3, u6, s6, h6, u7, s7, h7, u8, s8, h8, rc, s9, h9, hrc, rfl⟩ := h
  cases u2; cases u3; cases u6; cases u7; cases u8
  have hrc0 : rc = 0 := by simpa using hrc
  subst hrc0
  exact ⟨s2, s3, s6, s7, s8, h2, h3, h6, h7, h8, h9⟩

/-- The verifier's only account meta, read-only, lets it write nowhere. -/
theorem verifier_meta_readonly {mem : UInt64 → UInt8} {buf a b c d e : UInt64} {cp : List UInt8}
    (h8 : memReadU64 mem (buf + 8) = buf + 40) (h16 : memReadU64 mem (buf + 16) = 1) (hw : mem (buf + 40 + 8) = 0) :
    ∀ info, cpiMetaAllowsWrite mem (decodeCpiInvocation mem buf a b c d cp e) info = false := by
  intro info
  unfold cpiMetaAllowsWrite
  simp only [decodeCpiInvocation, h8, h16, show (1 : UInt64).toNat = 0 + 1 from rfl, decodeCpiMetas, hw]
  split <;> simp

/-- A successful `verifyCpi` (with `verifyCpi_ok`'s hypotheses) changes memory only in its 816-byte stack buffer,
    lowers the stack pointer by 816 and keeps the rest of the state: the verifier, passed its one account read-only,
    can write nothing. -/
theorem verifyCpi_frame {verifier keyAccount offset digestPtr sigPtr : UInt64} {s s' : SvmState}
    (hsp : 816 ≤ s.stackSp.toNat)
    (hdig : digestPtr.toNat + 32 ≤ s.stackSp.toNat - 816 ∨
      (s.stackSp.toNat ≤ digestPtr.toNat ∧ digestPtr.toNat + 32 ≤ 2 ^ 64))
    (hsig : sigPtr.toNat + 666 ≤ s.stackSp.toNat - 816 ∨
      (s.stackSp.toNat ≤ sigPtr.toNat ∧ sigPtr.toNat + 666 ≤ 2 ^ 64))
    (h : verifyCpi verifier keyAccount offset digestPtr sigPtr s = .ok () s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    s'.txDataAllocated = s.txDataAllocated ∧ s'.stackSp = s.stackSp - 816 ∧
    ∀ x : UInt64, ¬ inSpanNat (s.stackSp - 816) 816 x → s'.mem x = s.mem x := by
  obtain ⟨s2, s3, s6, s7, s8, h2, h3, h6, h7, h8, h9⟩ := verifyCpi_steps_eq h
  clear h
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
  clear hB hsp
  have e40 : (buf + 40).toNat = buf.toNat + 40 := add_toNat_of_le hb (by decide)
  have e56 : (buf + 56).toNat = buf.toNat + 56 := add_toNat_of_le hb (by decide)
  have e112 : (buf + 112).toNat = buf.toNat + 112 := add_toNat_of_le hb (by decide)
  have e113 : (buf + 113).toNat = buf.toNat + 113 := add_toNat_of_le hb (by decide)
  have e117 : (buf + 117).toNat = buf.toNat + 117 := add_toNat_of_le hb (by decide)
  have e149 : (buf + 149).toNat = buf.toNat + 149 := add_toNat_of_le hb (by decide)
  obtain ⟨sp2, c2, p2, t2, -, m28, -, f2⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by rw [e40]; omega) h2
  obtain ⟨sp3, c3, p3, t3, -, -, -, -, -, -, -, f3⟩ := writeAccountInfo_ok_spec _ _ _ _ (by rw [e56]; omega) h3
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hS : SIG_LEN.toNat = 666 := rfl
  obtain ⟨c6, p6, t6, sp6, f6, -⟩ := memcpy_ok h6 (by rw [e117, h32]; omega) (by omega)
  obtain ⟨c7, p7, t7, sp7, f7, -⟩ := memcpy_ok h7 (by rw [e149, hS]; omega) (by omega)
  obtain ⟨sp8, c8, p8, t8, -, i8, i16, -, -, f8⟩ := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) h8
  clear h2 h3 h6 h7 h8
  obtain ⟨outside, to2, -, -, -, -, -, -, -⟩ := verifyCpi_frames (m0 := s.mem) (B := buf.toNat)
    (fun x hx => f8 x (by unfold inSpanNat; omega)) (fun x hx => f7 x (by rw [e149, hS]; omega))
    (fun x hx => f6 x (by rw [e117, h32]; omega))
    (fun x hx => mem_writeU32_outside _ _ _ _ (by omega)
      (by unfold inSpan; rw [e113, show (4 : UInt64).toNat = 4 from rfl]; omega))
    (fun x hx => mem_writeU8_ne _ _ _ _ (fun h => hx (by rw [h, e112])))
    (fun x hx => f3 x (by unfold inSpanNat; rw [e56]; omega)) (fun x hx => f2 x (by unfold inSpanNat; rw [e40]; omega))
  clear f2 f3 f6 f7 f8
  have e408 : (buf + 40 + 8).toNat = buf.toNat + 48 := by
    rw [UInt64.toNat_add, e40, show (8 : UInt64).toNat = 8 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hw : s8.mem (buf + 40 + 8) = 0 := (to2 _ (by omega) (by omega)).trans m28
  have hs9 := invoke_readonly h9 (verifier_meta_readonly (by rw [memReadU64_eq]; exact i8)
    (by rw [memReadU64_eq]; exact i16) hw)
  subst hs9
  refine ⟨by rw [c8, c7, c6]; exact c3.trans c2, by rw [p8, p7, p6]; exact p3.trans p2,
    by rw [t8, t7, t6]; exact t3.trans t2, by rw [sp8, sp7, sp6]; show s3.stackSp = buf; rw [sp3, sp2],
    fun x hx => outside x ?_⟩
  unfold inSpanNat at hx; omega

/-! ### SOL out of the vault -/

/-- `pure_m` plus checked arithmetic and lamport reads. -/
macro "pure_m'" : tactic => `(tactic| repeat' (with_reducible first
  | intro _
  | apply PureM.bind | apply PureM.dite | apply PureM.ite | apply PureM.cond
  | exact PureM.pure _ | exact PureM.solanaPure _ | exact PureM.fail _ | exact PureM.require _ _
  | exact PureM.loadU8 _ _ | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _
  | exact PureM.rawLoadU8 _ | exact PureM.rawLoadU64 _ | exact PureM.pubkeyEq _ _
  | exact PureM.checkedAdd64 _ _ | exact PureM.checkedMul64 _ _ | exact PureM.lamports _
  | exact PureM.dataLen _ | exact PureM.readDataU8 _ _ | exact PureM.readDataU64 _ _))

/-- `minimumBalance` writes the Rent sysvar into 24 bytes just below the stack pointer, and nothing else. -/
theorem minimumBalance_frame {len v : UInt64} {s s' : SvmState} (h : minimumBalance len s = .ok v s')
    (hsp : 24 ≤ s.stackSp.toNat) :
    s'.cpiHandler = s.cpiHandler ∧ s'.stackSp = s.stackSp - 24 ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold minimumBalance at h
  obtain ⟨r, s1, hA, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hA' := (stackAlloc_ok_iff _ _ _ _).mp hA
  simp only [UInt64.reduceAdd, UInt64.reduceAnd] at hA'
  obtain ⟨rfl, rfl⟩ := hA'
  obtain ⟨rc, s2, hR, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have e := PureM.eq_state (by pure_m') h
  subst e
  have hr : (s.stackSp - 24).toNat = s.stackSp.toNat - 24 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))
  unfold sysGetRent at hR
  split at hR <;> cases hR
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · refine ⟨writeBytes_cpiHandler _ _ _, writeBytes_stackSp _ _ _, fun x hx => ?_⟩
    have hl := RentSysvar.toBytes_length s.rent
    have := s.stackSp.toNat_lt
    exact SvmState.writeBytes_mem_outside _ _ _ _ (by rw [hl, hr]; omega) (by rw [hl, hr]; omega)

/-- A successful `transferSol` (SOL out of the vault) changes memory at or above the stack pointer only in the two
    8-byte lamport fields, the authority's and the destination's. -/
theorem transferSol_frame {authority dest amount : UInt64} {s s' : SvmState}
    (h : transferSol authority dest amount s = .ok () s') (hsp : 24 ≤ s.stackSp.toNat)
    (ha : authority.toNat + 80 < 2 ^ 64) (hd : dest.toNat + 80 < 2 ^ 64) :
    s'.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → (x.toNat < authority.toNat + 72 ∨ authority.toNat + 80 ≤ x.toNat) →
      (x.toNat < dest.toNat + 72 ∨ dest.toNat + 80 ≤ x.toNat) → s'.mem x = s.mem x := by
  unfold transferSol at h
  simp only [bind_ok_iff, AccountView.dataLen, AccountView.lamports, AccountView.setLamports, rawLoadU64_ok_iff,
    require_ok_iff, checkedAdd64_ok_iff, rawStoreU64_ok_iff, and_assoc, exists_and_left, exists_eq_left] at h
  obtain ⟨_, s1, hM, -, -, -, _, _, rfl⟩ := h
  obtain ⟨mc, -, mf⟩ := minimumBalance_frame hM hsp
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have ea : (authority + ABI.accLamportsOffset).toNat = authority.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by rw [h72]; omega), h72]
  have ed : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by rw [h72]; omega), h72]
  refine ⟨mc, fun x hx h1 h2 => ?_⟩
  rw [mem_write_out (by rw [ed]; omega) (by rw [ed]; omega), mem_write_out (by rw [ea]; omega) (by rw [ea]; omega),
    mf x hx]

/-! ### Key replacement -/

/-- A successful `replaceKey` changes memory at or above the stack pointer only in the authority's prepared key,
    `[state + 74, state + 1098)`: below it are its 48 bytes of scratch (the hash entry and the candidate key's
    SHA-256). -/
theorem replaceKey_frame {authority candidate expected : UInt64} {progId : Ptr} {s s' : SvmState}
    (h : replaceKey authority candidate expected progId s = .ok () s') (hsp : 48 ≤ s.stackSp.toNat)
    (hst : (AccountView.dataPtr authority).toNat + 1098 ≤ 2 ^ 64)
    (hc : (AccountView.dataPtr candidate).toNat + 1098 ≤ 2 ^ 64) :
    s'.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
      (x.toNat < (AccountView.dataPtr authority).toNat + 74 ∨ (AccountView.dataPtr authority).toNat + 1098 ≤ x.toNat) →
      s'.mem x = s.mem x := by
  unfold replaceKey at h
  simp only [bind_ok_iff, require_ok_iff, pubkeyEq_ok_iff, AccountView.dataLen, AccountView.readDataU8,
    AccountView.readDataU64, rawLoadU64_ok_iff, rawLoadU8_ok_iff, stackAlloc_ok_iff, storeU64_ok_iff, and_assoc,
    exists_and_left, exists_eq_left, UInt64.reduceAdd, UInt64.reduceAnd] at h
  obtain ⟨-, -, -, _, _, _, _, _, _, s1, hsha, -, -, _, _, hcpy⟩ := h
  have hspl := s.stackSp.toNat_lt
  have hP : (PREPARED_OFFSET : UInt64).toNat = 74 := rfl
  have hL : (PREPARED_LEN : UInt64).toNat = 1024 := rfl
  have ea : (AccountView.dataPtr authority + PREPARED_OFFSET).toNat = (AccountView.dataPtr authority).toNat + 74 := by
    rw [u64_add_toNat_noWrap (by rw [hP]; omega), hP]
  have ec : (AccountView.dataPtr candidate + PREPARED_OFFSET).toNat = (AccountView.dataPtr candidate).toNat + 74 := by
    rw [u64_add_toNat_noWrap (by rw [hP]; omega), hP]
  obtain ⟨c4, -, -, -, f4, -⟩ := memcpy_ok hcpy (by rw [ea, hL]; omega) (by rw [ec, hL]; omega)
  have hsc := sysSha256_cpiHandler hsha
  have t : (s.stackSp - 48).toNat = s.stackSp.toNat - 48 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))
  have t0 : (s.stackSp - 48 + 0).toNat = s.stackSp.toNat - 48 := by rw [UInt64.add_zero, t]
  have t8 : (s.stackSp - 48 + 8).toNat = s.stackSp.toNat - 40 := by
    rw [u64_add_toNat_noWrap (by rw [t]; simp; omega), t]; simp; omega
  have t16 : (s.stackSp - 48 + 16).toNat = s.stackSp.toNat - 32 := by
    rw [u64_add_toNat_noWrap (by rw [t]; simp; omega), t]; simp; omega
  have below : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s1.mem x = s.mem x := by
    intro x hx
    unfold LeanSVM.sha256 sysSha256 at hsha
    split at hsha <;> cases hsha
    · rw [mem_write_out (by rw [t8]; omega) (by rw [t8]; omega), mem_write_out (by rw [t0]; omega) (by rw [t0]; omega)]
    · rw [SvmState.writeBytes_mem_outside _ _ _ _ (by simp only [Sha256.hash_length, t16]; omega)
          (by simp only [Sha256.hash_length, t16]; omega),
        mem_write_out (by rw [t8]; omega) (by rw [t8]; omega), mem_write_out (by rw [t0]; omega) (by rw [t0]; omega)]
  refine ⟨by rw [c4, hsc]; rfl, fun x hx hout => ?_⟩
  rw [f4 x (by rw [ea, hL]; omega), below x hx]

end FalconGuardLean.Proofs
