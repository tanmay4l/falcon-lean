/-
  A successful `Execute` or `Approve` leaves the authority's stored nonce exactly one higher.
-/
import FalconGuardLean.Proofs.Frames
import FalconGuardLean.Proofs.Invoke

open LeanSVM LeanSVM.Verify FalconGuardLean.Guard

namespace FalconGuardLean.Proofs

/-- `[p, p + n)` lies outside the bytes `finishAction` writes in the authority's data, `[d + 2, d + 3269)`. -/
def OutW (d p : UInt64) (n : Nat) : Prop := p.toNat + n ≤ d.toNat + 2 ∨ d.toNat + 3269 ≤ p.toNat

/-- `t'` agrees with `t` outside `[d + 2, d + 3269)`. -/
def AgreeW (d : UInt64) (t t' : SvmState) : Prop :=
  ∀ x : UInt64, (x.toNat < d.toNat + 2 ∨ d.toNat + 3269 ≤ x.toNat) → t'.mem x = t.mem x

theorem readU64_agreeW {d p : UInt64} {t t' : SvmState} (h : AgreeW d t t') (ho : OutW d p 8) (hw : p.toNat + 8 < 2 ^ 64) :
    t'.readU64 p = t.readU64 p :=
  readU64_eq_of_memEqRange (by omega) fun x hx => h x (by
    unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; unfold OutW at ho; omega)

theorem readU8_agreeW {d p : UInt64} {t t' : SvmState} (h : AgreeW d t t') (ho : OutW d p 1) : t'.readU8 p = t.readU8 p :=
  h p (by unfold OutW at ho; omega)

theorem readPubkey_agreeW {d p : UInt64} {t t' : SvmState} (h : AgreeW d t t') (ho : OutW d p 32)
    (hw : p.toNat + 32 < 2 ^ 64) : readPubkey t' p = readPubkey t p := by
  have e : ∀ c : UInt64, c.toNat ≤ 24 → t'.readU64 (p + c) = t.readU64 (p + c) := fun c hc => by
    have : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    exact readU64_agreeW h (by unfold OutW at ho ⊢; omega) (by omega)
  have e0 := e 0 (by decide)
  simp only [UInt64.add_zero] at e0
  simp only [readPubkey, e0, e 8 (by decide), e 16 (by decide), e 24 (by decide)]

theorem dataPtr_toNat {a : UInt64} (haw : a.toNat + 88 < 2 ^ 64) : (AccountView.dataPtr a).toNat = a.toNat + 88 := by
  show (a + 88).toNat = _; exact u64_add_toNat_noWrap (by have : (88 : UInt64).toNat = 88 := rfl; omega)

/-- Inside an account region apart from the authority's, or in the authority's header, nothing `finishAction` writes. -/
theorem outW_of_apart {a v dl dla c : UInt64} {n : Nat} (hc : c.toNat + n ≤ 88)
    (hv : v = a ∨ v.toNat + 88 + dl.toNat + 10240 ≤ a.toNat ∨ a.toNat + 88 + dla.toNat + 10240 ≤ v.toNat)
    (hvw : v.toNat + 88 < 2 ^ 64) (haw : a.toNat + 88 < 2 ^ 64) : OutW (AccountView.dataPtr a) (v + c) n := by
  have hcv : (v + c).toNat = v.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  unfold OutW; rw [dataPtr_toNat haw, hcv]
  rcases hv with rfl | h | h <;> omega

/-- `InvokeLayout` survives `finishAction`'s own writes in the authority's data, when the views and flags it reads
    lie outside them. -/
theorem invokeLayout_transfer {authority views flagsPtr count : UInt64} {t t2 : SvmState}
    (hL : InvokeLayout t authority views 2 flagsPtr count) (hA : AgreeW (AccountView.dataPtr authority) t t2)
    (hsp : t2.stackSp = t.stackSp)
    (hV : ∀ j : UInt64, j < count → OutW (AccountView.dataPtr authority) (views + (2 + j) * 8) 8)
    (hF : ∀ j : UInt64, j < count → OutW (AccountView.dataPtr authority) (flagsPtr + j) 1) :
    InvokeLayout t2 authority views 2 flagsPtr count := by
  obtain ⟨hroom, hc, hA1, hA2, hVA, hFA, hAA, hAF, hAp, hSO⟩ := hL
  have hspl := t.stackSp.toNat_lt
  have haw : authority.toNat + 88 < 2 ^ 64 := by omega
  have hal : t2.readU64 (authority + ABI.accDataLenOffset) = t.readU64 (authority + ABI.accDataLenOffset) :=
    readU64_agreeW hA (outW_of_apart (dl := 0) (dla := 0) (by decide) (Or.inl rfl) haw haw) (by
      have : (authority + ABI.accDataLenOffset).toNat = authority.toNat + 80 := u64_add_toNat_noWrap (by
        have : (80 : UInt64).toNat = 80 := rfl; simp only [ABI.accDataLenOffset] at *; omega)
      omega)
  have hv : ∀ j : UInt64, j < count → t2.readU64 (views + (2 + j) * 8) = t.readU64 (views + (2 + j) * 8) :=
    fun j hj => readU64_agreeW hA (hV j hj) (hVA j hj).2
  have hvw : ∀ j : UInt64, j < count → (t.readU64 (views + (2 + j) * 8)).toNat + 88 < 2 ^ 64 := fun j hj => by
    have := hAF j hj; omega
  have hvl : ∀ j : UInt64, j < count → t2.readU64 (t.readU64 (views + (2 + j) * 8) + ABI.accDataLenOffset)
      = t.readU64 (t.readU64 (views + (2 + j) * 8) + ABI.accDataLenOffset) := fun j hj =>
    readU64_agreeW hA (outW_of_apart (by decide) (hAp j hj) (hvw j hj) haw) (by
      have : (t.readU64 (views + (2 + j) * 8) + ABI.accDataLenOffset).toNat = (t.readU64 (views + (2 + j) * 8)).toNat + 80 :=
        u64_add_toNat_noWrap (by have := hvw j hj; have : (80 : UInt64).toNat = 80 := rfl; simp only [ABI.accDataLenOffset] at *; omega)
      have := hvw j hj; omega)
  refine ⟨hsp ▸ hroom, hc, hsp ▸ hA1, hal ▸ hA2, fun j hj => hsp ▸ hVA j hj, fun j hj => hsp ▸ hFA j hj,
    fun j hj => by rw [hsp, hv j hj]; exact hAA j hj, fun j hj => by rw [hv j hj, hvl j hj]; exact hAF j hj,
    fun j hj => by rw [hv j hj, hvl j hj, hal]; exact hAp j hj, fun j hj hk => ?_⟩
  rw [hv j hj] at hk
  have hkey : readPubkey t2 (AccountView.keyPtr (t.readU64 (views + (2 + j) * 8)))
      = readPubkey t (AccountView.keyPtr (t.readU64 (views + (2 + j) * 8))) :=
    readPubkey_agreeW hA (outW_of_apart (by decide) (hAp j hj) (hvw j hj) haw) (by
      show (t.readU64 (views + (2 + j) * 8) + 8).toNat + 32 < 2 ^ 64
      have := hvw j hj
      rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)]
      have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hka : readPubkey t2 (AccountView.keyPtr authority) = readPubkey t (AccountView.keyPtr authority) :=
    readPubkey_agreeW hA (outW_of_apart (dl := 0) (dla := 0) (by decide) (Or.inl rfl) haw haw) (by
      show (authority + 8).toNat + 32 < 2 ^ 64
      rw [u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)]
      have : (8 : UInt64).toNat = 8 := rfl; omega)
  rw [hkey, hka] at hk
  rw [readU8_agreeW hA (hF j hj)]
  exact hSO j hj hk

/-- What the last part of `finishAction` needs when the action is not the guard's own: the views and flags it reads
    lie outside its own writes, the destination of a System transfer is the authority or an account apart from it,
    and the target call's `InvokeLayout`. -/
structure FinalOK (t : SvmState) (authority views flagsPtr count : UInt64) : Prop where
  layout : InvokeLayout t authority views 2 flagsPtr count
  viewsOut : ∀ j : UInt64, j < count → OutW (AccountView.dataPtr authority) (views + (2 + j) * 8) 8
  flagsOut : ∀ j : UInt64, j < count → OutW (AccountView.dataPtr authority) (flagsPtr + j) 1
  view3Out : OutW (AccountView.dataPtr authority) (views + 3 * 8) 8 ∧ (views + 3 * 8).toNat + 8 < 2 ^ 64
  destApart : t.readU64 (views + 3 * 8) = authority ∨
    (t.readU64 (views + 3 * 8)).toNat + 88 ≤ authority.toNat ∨ authority.toNat + 88 + 3269 ≤ (t.readU64 (views + 3 * 8)).toNat
  destFits : (t.readU64 (views + 3 * 8)).toNat + 88 < 2 ^ 64
  dataLen : 10 ≤ (t.readU64 (authority + ABI.accDataLenOffset)).toNat

/-- The action at the end of `finishAction` leaves the nonce cell `[d + 2, d + 10)` alone. -/
theorem final_keeps {views authority target flagsPtr payloadPtr payloadLen count : UInt64}
    {isQuorum isLocal isSys : Bool} {t t3 t' : SvmState}
    (hw : authority.toNat + 88 + 3269 < 2 ^ 64) (hF : isLocal = false → FinalOK t authority views flagsPtr count)
    (hA : AgreeW (AccountView.dataPtr authority) t t3) (hsp3 : t3.stackSp = t.stackSp)
    (h : (do
      if isLocal then
        pure ()
      else if isSys then
        transferSol authority (← viewAt views 3) (← loadU64 payloadPtr 4)
      else
        invokeTarget target authority views 2 flagsPtr payloadPtr payloadLen count isQuorum : SolanaM Unit) t3 = .ok () t') :
    ∀ x : UInt64, authority.toNat + 90 ≤ x.toNat → x.toNat < authority.toNat + 98 → t'.mem x = t3.mem x := by
  intro x hx1 hx2
  have hd := dataPtr_toNat (a := authority) (by omega)
  split at h
  · cases h; rfl
  · rename_i hl
    have hF := hF (by simpa using hl)
    have hsp := hF.layout.room; have habove := hF.layout.authAbove
    split at h
    · rw [bind_ok_iff] at h
      obtain ⟨dv, t4, h4, h⟩ := h
      rw [bind_ok_iff] at h
      obtain ⟨av, t5, h5, ht⟩ := h
      unfold viewAt at h4
      obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h4
      obtain ⟨-, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h5
      have hv3 := readU64_agreeW hA hF.view3Out.1 hF.view3Out.2
      rw [hv3] at ht
      have hdf := hF.destFits; have hda := hF.destApart
      obtain ⟨-, hfr⟩ := transferSol_frame ht (by rw [hsp3]; omega) (by omega) (by omega)
      refine hfr x (by rw [hsp3]; omega) (by omega) ?_
      rcases hda with e | e | e
      · rw [e]; omega
      · omega
      · omega
    · have hI := invokeLayout_transfer hF.layout hA hsp3 hF.viewsOut hF.flagsOut
      have hlen : t3.readU64 (authority + ABI.accDataLenOffset) = t.readU64 (authority + ABI.accDataLenOffset) :=
        readU64_agreeW hA (outW_of_apart (dl := 0) (dla := 0) (by decide) (Or.inl rfl) (by omega) (by omega)) (by
          have : (authority + ABI.accDataLenOffset).toNat = authority.toNat + 80 := u64_add_toNat_noWrap (by
            have : (80 : UInt64).toNat = 80 := rfl; simp only [ABI.accDataLenOffset] at *; omega)
          omega)
      have hl10 := hF.dataLen
      exact invokeTarget_preserves_authority hI h x (by omega) (by rw [hlen]; omega)

/-- The rest of `finishAction` from the nonce write on: the nonce cell ends up holding `nonce + 1`. -/
theorem tail_nonce {views authority target flagsPtr payloadPtr payloadLen count nonce : UInt64}
    {isQuorum isLocal isSys : Bool} {t t' : SvmState}
    (hw : authority.toNat + 88 + 3269 < 2 ^ 64) (hF : isLocal = false → FinalOK t authority views flagsPtr count)
    (h : (do
      AccountView.writeDataU64 authority NONCE_OFFSET (nonce + 1)
      if isQuorum then
        memset (AccountView.dataPtr authority + APPROVALS_OFFSET) 0 (3 * APPROVAL_LEN)
      if isLocal then
        pure ()
      else if isSys then
        transferSol authority (← viewAt views 3) (← loadU64 payloadPtr 4)
      else
        invokeTarget target authority views 2 flagsPtr payloadPtr payloadLen count isQuorum : SolanaM Unit) t = .ok () t') :
    t'.readU64 (AccountView.dataPtr authority + NONCE_OFFSET) = nonce + 1 := by
  have hd := dataPtr_toNat (a := authority) (by omega)
  have hc : (AccountView.dataPtr authority + NONCE_OFFSET).toNat = authority.toNat + 90 := by
    rw [u64_add_toNat_noWrap (by rw [hd]; have : NONCE_OFFSET.toNat = 2 := rfl; omega), hd]; rfl
  have ecell : authority + (ABI.accDataOffset + NONCE_OFFSET) = AccountView.dataPtr authority + NONCE_OFFSET := by
    show authority + (88 + 2) = authority + 88 + 2
    rw [UInt64.add_assoc]
  rw [bind_ok_iff] at h
  obtain ⟨u, t2, hW, h⟩ := h
  unfold AccountView.writeDataU64 at hW
  rw [rawStoreU64_ok_iff, ecell] at hW
  subst hW
  -- The nonce write: `nonce + 1` in the cell, nothing else outside `[d + 2, d + 10)`.
  have hA2 : AgreeW (AccountView.dataPtr authority) t (t.writeU64 (AccountView.dataPtr authority + NONCE_OFFSET) (nonce + 1)) :=
    fun x hx => mem_write_out (by omega) (by omega)
  have hv2 : (t.writeU64 (AccountView.dataPtr authority + NONCE_OFFSET) (nonce + 1)).readU64
      (AccountView.dataPtr authority + NONCE_OFFSET) = nonce + 1 := SvmState.readU64_writeU64_same _ _ _
  have hsp2 : (t.writeU64 (AccountView.dataPtr authority + NONCE_OFFSET) (nonce + 1)).stackSp = t.stackSp := rfl
  generalize t.writeU64 (AccountView.dataPtr authority + NONCE_OFFSET) (nonce + 1) = t2 at hA2 hv2 hsp2 h
  -- The cell read back from a state that agrees with `t3` on the cell's eight bytes.
  have cell : ∀ {u u' : SvmState}, (∀ x : UInt64, authority.toNat + 90 ≤ x.toNat → x.toNat < authority.toNat + 98 →
      u'.mem x = u.mem x) → u'.readU64 (AccountView.dataPtr authority + NONCE_OFFSET)
        = u.readU64 (AccountView.dataPtr authority + NONCE_OFFSET) := fun hu =>
    readU64_eq_of_memEqRange (by omega) fun x hx => hu x
      (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
      (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  split at h
  · rw [bind_ok_iff] at h
    obtain ⟨_, t3, hm, hf⟩ := h
    obtain ⟨-, hsp3, hfr⟩ := clearApprovals_frame hm (by rw [hd]; omega)
    have hA3 : AgreeW (AccountView.dataPtr authority) t t3 := fun x hx => by
      rw [hfr x (by rw [hd] at hx ⊢; omega), hA2 x hx]
    rw [cell (final_keeps hw hF hA3 (hsp3.trans hsp2) hf),
      cell (fun x h1 h2 => hfr x (by rw [hd]; omega)), hv2]
  · rw [cell (final_keeps hw hF hA2 hsp2 h), hv2]

/-- `finishAction` from its nonce check on: `nonce + 1` ends up in the nonce cell, whatever the action. -/
theorem rest_nonce {views authority target flagsPtr payloadPtr payloadLen count nonce : UInt64} {progId : Ptr}
    {isQuorum isLocal isSys : Bool} {t t' : SvmState}
    (hw : authority.toNat + 88 + 3269 < 2 ^ 64) (hF : isLocal = false → FinalOK t authority views flagsPtr count)
    (h : (do
      SolanaM.require (nonce != 0xFFFFFFFFFFFFFFFF) E_NONCE_EXHAUSTED
      let op0 ← loadU8 payloadPtr 0
      if isLocal && op0 == 2 then
        replaceKey authority (← viewAt views 3) (payloadPtr + 1) progId
      AccountView.writeDataU64 authority NONCE_OFFSET (nonce + 1)
      if isQuorum then
        memset (AccountView.dataPtr authority + APPROVALS_OFFSET) 0 (3 * APPROVAL_LEN)
      if isLocal then
        pure ()
      else if isSys then
        transferSol authority (← viewAt views 3) (← loadU64 payloadPtr 4)
      else
        invokeTarget target authority views 2 flagsPtr payloadPtr payloadLen count isQuorum : SolanaM Unit) t = .ok () t') :
    t'.readU64 (AccountView.dataPtr authority + NONCE_OFFSET) = nonce + 1 := by
  rw [bind_ok_iff] at h
  obtain ⟨_, t1, hr, h⟩ := h
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hr
  rw [bind_ok_iff] at h
  obtain ⟨op0, t2, hl, h⟩ := h
  obtain ⟨-, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp hl
  split at h
  · rename_i hloc
    rw [bind_ok_iff] at h
    obtain ⟨cand, t3, hv, h⟩ := h
    rw [bind_ok_iff] at h
    obtain ⟨_, t4, -, h⟩ := h
    have hl' : isLocal = true := by simp only [Bool.and_eq_true] at hloc; exact hloc.1
    exact tail_nonce hw (fun hf => absurd (hl'.symm.trans hf) (by decide)) h
  · exact tail_nonce hw hF h

/-- **`finishAction` advances the nonce.** After a verified `Execute` or `Approve`, the authority's nonce cell holds
    `nonce + 1` once the action has run, whatever it was: the guard's own (key replacement, nonce burn), a System
    transfer, or a call to another program. -/
theorem finishAction_nonce {views authority target flagsPtr payloadPtr payloadLen count nonce hash member sa : UInt64}
    {progId : Ptr} {isQuorum isLocal isSys : Bool} {t t' : SvmState}
    (hw : authority.toNat + 88 + 3269 < 2 ^ 64) (hF : isLocal = false → FinalOK t authority views flagsPtr count)
    (h : finishAction views authority target flagsPtr payloadPtr payloadLen count nonce hash member sa progId
      isQuorum isLocal isSys t = .ok () t') :
    t'.readU64 (AccountView.dataPtr authority + NONCE_OFFSET) = nonce + 1 := by
  unfold finishAction at h
  split at h
  · rw [bind_ok_iff] at h
    obtain ⟨b, t1, hb, h⟩ := h
    have e1 := approvedByAnother_pure _ _ _ t b t1 hb
    subst e1
    rw [bind_ok_iff] at h
    obtain ⟨_, t2, hr, h⟩ := h
    obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hr
    exact rest_nonce hw hF h
  · exact rest_nonce hw hF h

/-- Where the runtime puts the accounts `executeOne` touches, relative to its starting state `s`, beyond
    `ExecuteLayout`. `a` is the authority (`s.readU64 views`), `v j` account `j`'s view, `dl v` its data length. -/
structure NonceLayout (s : SvmState) (views n : UInt64) (data : LeanSVM.ByteSlice) : Prop where
  /-- The stack has room for the guard's buffers down to the target call (the runtime gives 32 KiB). -/
  room : 4528 ≤ s.stackSp.toNat
  /-- The authority's serialized account lies in the input, above the stack. -/
  authAbove : s.stackSp.toNat ≤ (s.readU64 views).toNat
  /-- Its region, header + data + the runtime's 10 KiB realloc room, does not wrap. -/
  authFits : (s.readU64 views).toNat + 88 + (s.readU64 (s.readU64 views + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64
  /-- Every account lies in the input, above the stack. -/
  accAbove : ∀ j : UInt64, j < n → s.stackSp.toNat ≤ (s.readU64 (views + j * 8)).toNat
  /-- Every account's region does not wrap. -/
  accFits : ∀ j : UInt64, j < n → (s.readU64 (views + j * 8)).toNat + 88
    + (s.readU64 (s.readU64 (views + j * 8) + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64
  /-- An account is the authority itself (a repeat resolves to the same view) or is serialized apart from it. -/
  accApart : ∀ j : UInt64, j < n → s.readU64 (views + j * 8) = s.readU64 views ∨
    (s.readU64 (views + j * 8)).toNat + 88 + (s.readU64 (s.readU64 (views + j * 8) + ABI.accDataLenOffset)).toNat + 10240
      ≤ (s.readU64 views).toNat ∨
    (s.readU64 views).toNat + 88 + (s.readU64 (s.readU64 views + ABI.accDataLenOffset)).toNat + 10240
      ≤ (s.readU64 (views + j * 8)).toNat
  /-- The views array, 8 bytes per account on the entrypoint's stack frame, does not wrap. -/
  viewsFit : views.toNat + 8 * n.toNat < 2 ^ 64
  /-- The views array is not inside the authority's account. -/
  viewsApart : views.toNat + 8 * n.toNat ≤ (s.readU64 views).toNat ∨
    (s.readU64 views).toNat + 88 + (s.readU64 (s.readU64 views + ABI.accDataLenOffset)).toNat + 10240 ≤ views.toNat
  /-- The instruction data, serialized after the accounts, is not inside the authority's account. -/
  dataApart : data.ptr.toNat + data.len.toNat ≤ (s.readU64 views).toNat ∨
    (s.readU64 views).toNat + 88 + (s.readU64 (s.readU64 views + ABI.accDataLenOffset)).toNat + 10240 ≤ data.ptr.toNat

theorem view_index {n j : UInt64} (hn : 3 ≤ n.toNat) (hj : j < n - 3) : 2 + j < n ∧ (2 + j).toNat = 2 + j.toNat := by
  have hn3 : (n - 3).toNat = n.toNat - 3 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hn))]; rfl
  have := UInt64.lt_iff_toNat_lt.mp hj
  have := n.toNat_lt
  have e : (2 + j).toNat = 2 + j.toNat := by
    rw [u64_add_toNat_noWrap (by have : (2 : UInt64).toNat = 2 := rfl; omega)]; rfl
  exact ⟨UInt64.lt_iff_toNat_lt.mpr (by omega), e⟩

theorem view_toNat {views k n : UInt64} (hk : k.toNat < n.toNat) (hw : views.toNat + 8 * n.toNat < 2 ^ 64) :
    (views + k * 8).toNat = views.toNat + 8 * k.toNat := by
  have e : (k * 8).toNat = 8 * k.toNat := by
    rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [u64_add_toNat_noWrap (by omega), e]

theorem field_above {lo v c : UInt64} {k : Nat} (hv : lo.toNat ≤ v.toNat) (hc : c.toNat + k ≤ 88)
    (hw : v.toNat + 88 < 2 ^ 64) : Above lo (v + c) k := by
  have e : (v + c).toNat = v.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  exact ⟨by omega, by omega⟩

/-- `FinalOK` for the state `s5` the action runs from, out of the layout of the state `s` `executeOne` started in. -/
theorem finalOK_of {views n m : UInt64} {data : LeanSVM.ByteSlice} {progId : Ptr} {u : Unit} {s s1 s3 s5 : SvmState}
    (hL : ExecuteLayout s views n data progId m) (hN : NonceLayout s views n data)
    (hn : 3 ≤ n.toNat) (hc : (n - 3).toNat ≤ 32) (hc1 : 1 ≤ (n - 3).toNat)
    (hlen : 16 + 666 + 1 + (n - 3).toNat < data.len.toNat)
    (hdl : 10 ≤ (s.readU64 (s.readU64 views + ABI.accDataLenOffset)).toNat)
    (hS1 : SameAbove s.stackSp s s1) (hS5 : SameAbove s.stackSp s s5) (hsp5 : s5.stackSp.toNat + 2088 = s.stackSp.toNat)
    (hCheck : checkInstruction views 2 (s.readU64 views) (s.readU64 (views + 8)) (data.ptr + (16 + SIG_LEN) + 1)
      (data.ptr + (16 + SIG_LEN) + 1 + (n - 3)) (data.len - (16 + SIG_LEN + 1 + (n - 3))) (n - 3) progId s1 = .ok u s3) :
    FinalOK s5 (s.readU64 views) views (data.ptr + (16 + SIG_LEN) + 1) (n - 3) := by
  obtain ⟨hroom, hAA, hAF, hacA, hacF, hAp, hvw, hVp, hDp⟩ := hN
  have hspl := s.stackSp.toNat_lt
  have hn3 : (n - 3).toNat = n.toNat - 3 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hn))]; rfl
  have haw : (s.readU64 views).toNat + 88 < 2 ^ 64 := by omega
  -- Reads at and above the stack pointer are the same in s, s1 and s5.
  have aboveV : ∀ k : UInt64, k < n → Above s.stackSp (views + k * 8) 8 := hL.viewsAbove
  have accW : ∀ k : UInt64, k < n → (s.readU64 (views + k * 8)).toNat + 88 < 2 ^ 64 := fun k hk => by
    have := hacF k hk; omega
  have aboveL : ∀ k : UInt64, k < n → Above s.stackSp (s.readU64 (views + k * 8) + ABI.accDataLenOffset) 8 :=
    fun k hk => field_above (hacA k hk) (by decide) (accW k hk)
  have aboveLA : Above s.stackSp (s.readU64 views + ABI.accDataLenOffset) 8 := field_above hAA (by decide) haw
  have hv5 : ∀ k : UInt64, k < n → s5.readU64 (views + k * 8) = s.readU64 (views + k * 8) :=
    fun k hk => readU64_of_sameAbove hS5 (aboveV k hk)
  have hl5 : ∀ k : UInt64, k < n → s5.readU64 (s.readU64 (views + k * 8) + ABI.accDataLenOffset)
      = s.readU64 (s.readU64 (views + k * 8) + ABI.accDataLenOffset) := fun k hk => readU64_of_sameAbove hS5 (aboveL k hk)
  have ha5 : s5.readU64 (s.readU64 views + ABI.accDataLenOffset) = s.readU64 (s.readU64 views + ABI.accDataLenOffset) :=
    readU64_of_sameAbove hS5 aboveLA
  have hsp5le : s5.stackSp.toNat ≤ s.stackSp.toNat := by omega
  -- The flags: data bytes 683 + j.
  have hS : (16 + SIG_LEN + 1 : UInt64).toNat = 683 := rfl
  have hd1 := hL.dataAbove.1; have hd2 := hL.dataAbove.2
  have hF : (data.ptr + (16 + SIG_LEN) + 1).toNat = data.ptr.toNat + 683 := by
    rw [UInt64.add_assoc, u64_add_toNat_noWrap (by rw [hS]; omega), hS]
  have hFj : ∀ j : UInt64, j < n - 3 → (data.ptr + (16 + SIG_LEN) + 1 + j).toNat = data.ptr.toNat + 683 + j.toNat :=
    fun j hj => by
      have := UInt64.lt_iff_toNat_lt.mp hj
      rw [u64_add_toNat_noWrap (by rw [hF]; omega), hF]
  have hdA : (AccountView.dataPtr (s.readU64 views)).toNat = (s.readU64 views).toNat + 88 := dataPtr_toNat haw
  have hsig := checkInstruction_signer_only hCheck
  -- The authority's key and each account's key read the same in s1 and s5 as in s.
  have k0 := hL.keysAbove 0 (UInt64.lt_iff_toNat_lt.mpr (by simp; omega))
  simp only [UInt64.zero_mul, UInt64.add_zero] at k0
  refine ⟨⟨by omega, hc, by omega, by rw [ha5]; exact hAF, fun j hj => above_weaken (aboveV _ (view_index hn hj).1) hsp5le,
    fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj hk => ?_⟩,
    fun j hj => ?_, fun j hj => ?_, ⟨?_, ?_⟩, ?_, ?_, by rw [ha5]; exact hdl⟩
  · have := hFj j hj; have := UInt64.lt_iff_toNat_lt.mp hj; exact ⟨by omega, by omega⟩
  · rw [hv5 _ (view_index hn hj).1]; have := hacA _ (view_index hn hj).1; omega
  · rw [hv5 _ (view_index hn hj).1, hl5 _ (view_index hn hj).1]; exact hacF _ (view_index hn hj).1
  · rw [hv5 _ (view_index hn hj).1, hl5 _ (view_index hn hj).1, ha5]; exact hAp _ (view_index hn hj).1
  · obtain ⟨hk2, -⟩ := view_index hn hj
    rw [hv5 _ hk2, readPubkey_of_sameAbove_i hS5 (hL.keysAbove _ hk2), readPubkey_of_sameAbove_i hS5 k0] at hk
    have := hsig j hj (by
      rw [readU64_of_sameAbove hS1 (aboveV _ hk2), readPubkey_of_sameAbove_i hS1 (hL.keysAbove _ hk2),
        readPubkey_of_sameAbove_i hS1 k0]; exact hk)
    have hfa : Above s.stackSp (data.ptr + (16 + SIG_LEN) + 1 + j) 1 := by
      have := hFj j hj; have := UInt64.lt_iff_toNat_lt.mp hj; exact ⟨by omega, by omega⟩
    unfold SvmState.readU8 at this ⊢
    rw [hS5 _ hfa.1]; rw [hS1 _ hfa.1] at this; exact this
  · obtain ⟨hk2, he⟩ := view_index hn hj
    have := view_toNat (UInt64.lt_iff_toNat_lt.mp hk2) hvw
    have := UInt64.lt_iff_toNat_lt.mp hk2
    unfold OutW; rw [hdA]; rcases hVp with h | h <;> omega
  · have := hFj j hj; have := UInt64.lt_iff_toNat_lt.mp hj
    unfold OutW; rw [hdA]; rcases hDp with h | h <;> omega
  · have h3 : (3 : UInt64).toNat < n.toNat := by have : (3 : UInt64).toNat = 3 := rfl; omega
    have := view_toNat h3 hvw
    unfold OutW; rw [hdA]; have : (3 : UInt64).toNat = 3 := rfl; rcases hVp with h | h <;> omega
  · have h3 : (3 : UInt64).toNat < n.toNat := by have : (3 : UInt64).toNat = 3 := rfl; omega
    have := view_toNat h3 hvw; have : (3 : UInt64).toNat = 3 := rfl; omega
  · have h3 : (3 : UInt64) < n := UInt64.lt_iff_toNat_lt.mpr (by have : (3 : UInt64).toNat = 3 := rfl; omega)
    rw [hv5 _ h3]
    rcases hAp _ h3 with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  · have h3 : (3 : UInt64) < n := UInt64.lt_iff_toNat_lt.mpr (by have : (3 : UInt64).toNat = 3 := rfl; omega)
    rw [hv5 _ h3]; exact accW _ h3

/-- **The nonce theorem.** A successful `Execute` or `Approve` leaves the authority's stored nonce exactly one higher
    than it was, whatever the action (so the same signature, bound to the old nonce, is refused from then on). -/
theorem executeOne_advances_nonce {views n : UInt64} {data : LeanSVM.ByteSlice} {progId : Ptr} {sa m : UInt64}
    {s s' : SvmState} (hL : ExecuteLayout s views n data progId m) (hN : NonceLayout s views n data) (hsa : sa ≠ 1)
    (h : executeOne views n data progId sa m s = .ok () s') :
    s'.readU64 (AccountView.dataPtr (s.readU64 views) + NONCE_OFFSET)
      = s.readU64 (AccountView.dataPtr (s.readU64 views) + NONCE_OFFSET) + 1 := by
  have hroom := hL.room
  have hchk := executeOne_checked (by omega) h
  have hroomN := hN.room
  have hAF := hN.authFits
  unfold executeOne at h
  simp only [bind_ok_iff, require_ok_iff, stackAlloc_ok_iff, loadU64_ok_iff, loadU8_ok_iff, pubkeyEq_ok_iff,
    viewAt, isWritable_ok_iff, isSigner_ok_iff, isExecutable_ok_iff, keyIs_ok_iff, isPercolator, isLimitMatcher,
    isToken, isToken2022, isSystem, isLoader, isVerifier, rawLoadU64_ok_iff, rawLoadU8_ok_iff,
    AccountView.dataLen, AccountView.readDataU8, AccountView.readDataU64,
    and_assoc, exists_and_left, exists_eq_left, exists_const] at h
  simp only [readU8_stackSp, readU64_stackSp, readPubkey_stackSp, beq_iff_eq, decide_eq_true_eq, UInt64.reduceMul,
    UInt64.reduceAdd, UInt64.reduceAnd, UInt64.add_zero, UInt64.zero_mul] at h
  obtain ⟨hN3, -, -, -, -, hCount, -, -, -, a, s1, hClock, rfl, -, -, prot, s2, hProt, -, -, _, s3, hCheck, _, s4,
    hDig, _, s5, hVer, hFin⟩ := h
  have e2 := requiresQuorum_pure _ _ s1 prot s2 hProt; subst s2
  have e3 := checkInstruction_pure _ _ _ _ _ _ _ _ _ s1 _ s3 hCheck; subst s3
  have hspl := s.stackSp.toNat_lt
  have h72 : (s.stackSp - 72).toNat = s.stackSp.toNat - 72 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have : (72 : UInt64).toNat = 72 := rfl; omega))]
    rfl
  have hout : (s.stackSp - 72 + 40).toNat = s.stackSp.toNat - 32 := by
    rw [u64_add_toNat_noWrap (by rw [h72]; have : (40 : UInt64).toNat = 40 := rfl; omega), h72]
    have : (40 : UInt64).toNat = 40 := rfl; omega
  obtain ⟨hCsp, -, hCf⟩ := getClock_frame hClock (by rw [h72]; omega)
  have hS1 : SameAbove s.stackSp s s1 := fun x hx => by
    rw [hCf x (by right; rw [h72]; omega)]; try rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCount
  obtain ⟨⟨hc1', hc2⟩, hc3⟩ := hCount
  have hn3 : 3 ≤ n.toNat := UInt64.le_iff_toNat_le.mp hN3
  have hc : (n - 3).toNat ≤ 32 := UInt64.le_iff_toNat_le.mp hc2
  have hc1 : 1 ≤ (n - 3).toNat := UInt64.le_iff_toNat_le.mp hc1'
  have hS : (16 + SIG_LEN + 1 : UInt64).toNat = 683 := rfl
  have hlen : 16 + 666 + 1 + (n - 3).toNat < data.len.toNat := by
    have e : (16 + SIG_LEN + 1 + (n - 3)).toNat = 683 + (n - 3).toNat := by
      rw [u64_add_toNat_noWrap (by rw [hS]; omega), hS]
    have := UInt64.lt_iff_toNat_lt.mp hc3; omega
  have hDI : DigestInputs s1 s1.stackSp (s.stackSp - 72 + 40) progId (s.readU64 views) (s.readU64 (views + 8))
      data.ptr (data.ptr + (16 + SIG_LEN) + 1) (data.ptr + (16 + SIG_LEN) + 1 + (n - 3))
      (data.len - (16 + SIG_LEN + 1 + (n - 3))) views (n - 3) := by
    rw [hCsp]
    exact digestInputs_of_layout hL hS1 (by show (s.stackSp - 72).toNat ≤ _; omega)
      (by show 1200 ≤ (s.stackSp - 72).toNat; omega)
      ⟨by show (s.stackSp - 72).toNat ≤ _; omega, by omega⟩ hn3 hc hlen
  obtain ⟨-, -, hDsp, hDf⟩ := digest_ok hDI hDig
  have hS4 : SameAbove s.stackSp s s4 := fun x hx => by
    rw [hDf x (by rw [hCsp]; show (s.stackSp - 72).toNat ≤ _; omega) (by unfold inSpanNat; omega), hS1 x hx]
  have h4sp : s4.stackSp.toNat = s.stackSp.toNat - 1272 := by
    rw [hDsp, hCsp]; show (s.stackSp - 72 - 1200).toNat = _
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h72]; have : (1200 : UInt64).toNat = 1200 := rfl; omega)), h72]
    have : (1200 : UInt64).toNat = 1200 := rfl; omega
  have hd1 := hL.dataAbove.1; have hd2 := hL.dataAbove.2
  have hsig : (data.ptr + 16).toNat = data.ptr.toNat + 16 :=
    u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)
  -- The verifier call changes nothing outside its own buffer.
  obtain ⟨-, -, -, h5sp, h5f⟩ := verifyCpi_frame (by omega) (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩) hVer
  have hB : (s4.stackSp - 816).toNat = s.stackSp.toNat - 2088 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have : (816 : UInt64).toNat = 816 := rfl; omega)), h4sp]
    have : (816 : UInt64).toNat = 816 := rfl; omega
  have hS5 : SameAbove s.stackSp s s5 := fun x hx => by
    rw [h5f x (by unfold inSpanNat; omega), hS4 x hx]
  have hsp5 : s5.stackSp.toNat + 2088 = s.stackSp.toNat := by rw [h5sp, hB]; omega
  -- The action: Execute or Approve, so finishAction.
  simp only [hsa, ↓reduceIte] at hFin
  have hdl : 10 ≤ (s.readU64 (s.readU64 views + ABI.accDataLenOffset)).toNat := by
    rcases hchk.layout with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> decide
  have hres := finishAction_nonce (by omega)
    (fun _ => finalOK_of hL hN hn3 hc hc1 hlen hdl hS1 hS5 hsp5 hCheck) hFin
  have ecell : AccountView.dataPtr (s.readU64 views) + NONCE_OFFSET
      = s.readU64 views + (ABI.accDataOffset + NONCE_OFFSET) := by
    show s.readU64 views + 88 + 2 = s.readU64 views + (88 + 2)
    rw [UInt64.add_assoc]
  rw [hres, ecell, ← hchk.nonce]

end FalconGuardLean.Proofs
