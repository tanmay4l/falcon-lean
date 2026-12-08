/-
  The guard's batch digest: `batchDigest` writes SHA-256 of exactly the signed batch message, read from memory as it was.
-/
import FalconGuardLean.Proofs.Batch

open LeanSVM LeanSVM.Verify FalconGuardLean.Guard

namespace FalconGuardLean.Proofs

/-- The batch domain, the Rust guard's `BATCH_DOMAIN` (ASCII, one byte per character). -/
def BATCH_DOMAIN : List UInt8 := "quantperp/falcon-portfolio/execute-batch/v1".toList.map (fun c => c.toNat.toUInt8)

theorem writeBatchDomain_ok {p : UInt64} {s s' : SvmState} (h : writeBatchDomain p s = .ok () s') :
    s'.readBytes p 43 = BATCH_DOMAIN ∧ s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, (∀ k : UInt64, k < 43 → x ≠ p + k) → s'.mem x = s.mem x := by
  unfold writeBatchDomain at h
  simp only [bind_ok_iff, storeU64_ok_iff, storeU8_ok_iff, exists_eq_left, exists_const] at h
  subst h
  refine ⟨?_, rfl, rfl, ?_⟩
  · simp only [SvmState.readBytes, SvmState.readU8, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16,
      SvmState.writeU8, UInt64.add_assoc, UInt64.reduceAdd, add_cancel_beq, self_beq_add, UInt64.add_zero]
    simp (config := { decide := true }) only [↓reduceIte, beq_self_eq_true]
  · intro x hx
    have hne : ∀ c : UInt64, c < 43 → (x == p + c) = false := fun c hc => beq_eq_false_iff_ne.mpr (hx c hc)
    have h0 : (x == p) = false := by simpa using hne 0 (by decide)
    simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, UInt64.add_assoc,
      UInt64.reduceAdd, UInt64.add_zero, h0]
    simp (disch := decide) only [hne, Bool.false_eq_true, ↓reduceIte]

/-- One batch item's hash entries, bytes read in `t`: the target's key, the account count byte, each account's key and
    flag, the two length bytes after the flags, and the payload. -/
def itemBytes (t : SvmState) (targetKey countPtr flagsPtr count payloadPtr len : UInt64) (key : UInt64 → UInt64) :
    List UInt8 :=
  t.readBytes targetKey 32 ++ t.readBytes countPtr 1 ++ accountsBytes t key flagsPtr 0 count.toNat
    ++ t.readBytes (flagsPtr + count) 2 ++ t.readBytes payloadPtr len.toNat

/-- Items `i, i+1, ..` of the 48-byte item table at `items` (fields read in `s0`: +0 the target's index in `views`, +8
    the account count, +16 the flags, +24 the payload, +32 its length, +40 the count byte), bytes read in `t`. -/
def batchItemsBytes (t s0 : SvmState) (items views : UInt64) (i : UInt64) : Nat → List UInt8
  | 0 => []
  | m + 1 =>
    itemBytes t (AccountView.keyPtr (s0.readU64 (views + s0.readU64 (items + 48 * i + 0) * 8)))
      (s0.readU64 (items + 48 * i + 40)) (s0.readU64 (items + 48 * i + 16)) (s0.readU64 (items + 48 * i + 8))
      (s0.readU64 (items + 48 * i + 24)) (s0.readU64 (items + 48 * i + 32))
      (fun j => AccountView.keyPtr (s0.readU64 (views + (s0.readU64 (items + 48 * i + 0) + 1 + j) * 8)))
    ++ batchItemsBytes t s0 items views (i + 1) m

/-- The number of 16-byte hash entries items `i, i+1, ..` take: 4 + 2 per account each. -/
def batchEntries (s0 : SvmState) (items i : UInt64) : Nat → Nat
  | 0 => 0
  | m + 1 => 4 + 2 * (s0.readU64 (items + 48 * i + 8)).toNat + batchEntries s0 items (i + 1) m

theorem keep1 {t : SvmState} {a c v : UInt64} (ha : a.toNat + 8 ≤ c.toNat) (hc : c.toNat + 8 < 2 ^ 64) :
    (t.writeU64 a v).readU64 c = t.readU64 c :=
  readU64_write_disj (Or.inl ha) (by omega) hc

/-- One item's entries read back: two header entries at `vals`, `2 cnt` account entries at `vals + 32`, two tail
    entries at `vals + 32 + 32 cnt`. -/
theorem readSliceVec_item (t : SvmState) (vals key cptr fp cnt pl ln : UInt64) (keyf : UInt64 → UInt64)
    (hc : cnt.toNat ≤ 32)
    (h0 : t.readU64 (vals + 0) = key) (h8 : t.readU64 (vals + 8) = 32) (h16 : t.readU64 (vals + 16) = cptr)
    (h24 : t.readU64 (vals + 24) = 1)
    (hacc : ∀ j : Nat, j < cnt.toNat → AccountEntry t (vals + 32) fp (0 + j.toUInt64) (keyf (0 + j.toUInt64)))
    (hT0 : t.readU64 (vals + 32 + 32 * cnt + 0) = fp + cnt) (hT8 : t.readU64 (vals + 32 + 32 * cnt + 8) = 2)
    (hT16 : t.readU64 (vals + 32 + 32 * cnt + 16) = pl) (hT24 : t.readU64 (vals + 32 + 32 * cnt + 24) = ln) :
    t.readSliceVec vals (4 + 2 * cnt.toNat) = itemBytes t key cptr fp cnt pl ln keyf := by
  rw [show 4 + 2 * cnt.toNat = 2 + (2 * cnt.toNat + 2) by omega, readSliceVec_append, readSliceVec_append]
  have e2 : vals + 16 * (2 : Nat).toUInt64 = vals + 32 + 0 * 32 := by
    simp only [show (2 : Nat).toUInt64 = 2 from rfl, UInt64.zero_mul, UInt64.add_zero, UInt64.reduceMul]
  have eT : vals + 32 + 0 * 32 + 16 * (2 * cnt.toNat).toUInt64 = vals + 32 + 32 * cnt := by
    simp only [UInt64.zero_mul, UInt64.add_zero]
    congr 1
    apply UInt64.toNat_inj.mp
    have e1 : (2 * cnt.toNat).toUInt64.toNat = 2 * cnt.toNat := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_mul, UInt64.toNat_mul, e1, show (16 : UInt64).toNat = 16 from rfl,
      show (32 : UInt64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [e2, readSliceVec_accounts t (vals + 32) fp keyf cnt.toNat 0 hacc, eT]
  simp only [UInt64.add_zero] at h0 hT0
  simp only [SvmState.readSliceVec, UInt64.add_assoc, UInt64.reduceAdd] at h8 h16 h24 hT0 hT8 hT16 hT24 ⊢
  rw [h0, h8, h16, h24, hT0, hT8, hT16, hT24]
  simp only [itemBytes, UInt64.reduceToNat, List.append_assoc, List.append_nil]

/-- Four words written at `b + 0, 8, 16, 24`. -/
def four (t : SvmState) (b v0 v1 v2 v3 : UInt64) : SvmState :=
  (((t.writeU64 (b + 0) v0).writeU64 (b + 8) v1).writeU64 (b + 16) v2).writeU64 (b + 24) v3

theorem four_ok (t : SvmState) (b v0 v1 v2 v3 : UInt64) (hb : b.toNat + 32 < 2 ^ 64) :
    (four t b v0 v1 v2 v3).readU64 (b + 0) = v0 ∧ (four t b v0 v1 v2 v3).readU64 (b + 8) = v1 ∧
    (four t b v0 v1 v2 v3).readU64 (b + 16) = v2 ∧ (four t b v0 v1 v2 v3).readU64 (b + 24) = v3 ∧
    (four t b v0 v1 v2 v3).stackSp = t.stackSp ∧ (four t b v0 v1 v2 v3).cpiHandler = t.cpiHandler ∧
    ∀ x : UInt64, (x.toNat < b.toNat ∨ b.toNat + 32 ≤ x.toNat) → (four t b v0 v1 v2 v3).mem x = t.mem x := by
  have e : ∀ c : UInt64, c.toNat ≤ 24 → (b + c).toNat = b.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have e0 := e 0 (by decide); have e8 := e 8 (by decide); have e16 := e 16 (by decide); have e24 := e 24 (by decide)
  simp only [UInt64.reduceToNat] at e0 e8 e16 e24
  unfold four
  refine ⟨?_, ?_, ?_, SvmState.readU64_writeU64_same _ _ _, rfl, rfl, fun x hx => ?_⟩
  · rw [readU64_write_disj (by omega) (by omega) (by omega), readU64_write_disj (by omega) (by omega) (by omega),
      readU64_write_disj (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [readU64_write_disj (by omega) (by omega) (by omega), readU64_write_disj (by omega) (by omega) (by omega),
      SvmState.readU64_writeU64_same]
  · rw [readU64_write_disj (by omega) (by omega) (by omega), SvmState.readU64_writeU64_same]
  · rw [mem_write_out (by omega) (by omega), mem_write_out (by omega) (by omega), mem_write_out (by omega) (by omega),
      mem_write_out (by omega) (by omega)]

/-- What `batchDigestLoop` reads, for item `j`, lies at or above `hi` (above everything it writes). -/
structure ItemReads (s0 : SvmState) (hi views items j : UInt64) : Prop where
  table : Above hi (items + 48 * j) 48
  countLe : (s0.readU64 (items + 48 * j + 8)).toNat ≤ 32
  target : Above hi (views + s0.readU64 (items + 48 * j + 0) * 8) 8
  accounts : ∀ jj : UInt64, jj < s0.readU64 (items + 48 * j + 8) →
    Above hi (views + (s0.readU64 (items + 48 * j + 0) + 1 + jj) * 8) 8

theorem field_eq {s0 s : SvmState} {hi it c : UInt64} (hs0 : SameAbove hi s0 s) (tbl : Above hi it 48)
    (hc : c.toNat ≤ 40) : s.readU64 (it + c) = s0.readU64 (it + c) :=
  readU64_of_sameAbove hs0 (above_off (m := 8) tbl (by omega))

/-- One item's head writes and account entries (`digestAccountsLoop`), over plain variables. -/
theorem head_step {s0 s s1 : SvmState} {vals it views ix fp cnt hi K : UInt64} {E : Nat}
    (hs0 : SameAbove hi s0 s) (tbl : Above hi it 48) (hcnt : cnt.toNat ≤ 32)
    (haccts : ∀ jj : UInt64, jj < cnt → Above hi (views + (ix + 1 + jj) * 8) 8)
    (hW : vals.toNat + 16 * (4 + 2 * cnt.toNat + E) ≤ hi.toNat)
    (hloop : digestAccountsLoop (vals + 32) views (ix + 1) fp 0 cnt
      ((((s.writeU64 (vals + 0) K).writeU64 (vals + 8) 32).writeU64 (vals + 16)
        (((s.writeU64 (vals + 0) K).writeU64 (vals + 8) 32).readU64 (it + 40))).writeU64 (vals + 24) 1) = .ok () s1) :
    SameAbove hi s0 s1 ∧ s1.stackSp = s.stackSp ∧ s1.cpiHandler = s.cpiHandler ∧
    (∀ x : UInt64, (x.toNat < vals.toNat ∨ vals.toNat + 32 + 32 * cnt.toNat ≤ x.toNat) → s1.mem x = s.mem x) ∧
    s1.readU64 (vals + 0) = K ∧ s1.readU64 (vals + 8) = 32 ∧ s1.readU64 (vals + 16) = s0.readU64 (it + 40) ∧
    s1.readU64 (vals + 24) = 1 ∧
    ∀ j : Nat, j < cnt.toNat → AccountEntry s1 (vals + 32) fp (0 + j.toUInt64)
      ((fun j => AccountView.keyPtr (s0.readU64 (views + (ix + 1 + j) * 8))) (0 + j.toUInt64)) := by
  have hhi := hi.toNat_lt
  have ht1 := tbl.1; have ht2 := tbl.2
  have it40 : (it + 40).toNat = it.toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have ve : ∀ c : UInt64, c.toNat ≤ 32 → (vals + c).toNat = vals.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have v0 := ve 0 (by decide); have v8 := ve 8 (by decide); have v32 := ve 32 (by decide)
  simp only [UInt64.reduceToNat] at v0 v8 v32
  rw [keep1 (by omega) (by omega), keep1 (by omega) (by omega),
    readU64_of_sameAbove hs0 (above_off (m := 8) (c := 40) tbl (by decide))] at hloop
  obtain ⟨hA0, hA8, hA16, hA24, hAsp, hAcpi, hAf⟩ := four_ok s vals K 32 (s0.readU64 (it + 40)) 1 (by omega)
  unfold four at hA0 hA8 hA16 hA24 hAsp hAcpi hAf
  obtain ⟨hLsp, hLcpi, hLf, hLe⟩ := digestAccountsLoop_ok (vals := vals + 32) (by rw [v32]; omega)
    (fun j hj => by
      obtain ⟨a1, a2⟩ := haccts j hj
      exact ⟨by rw [v32]; omega, by omega⟩) hloop
  have hSA : SameAbove hi s0 (((((s.writeU64 (vals + 0) K).writeU64 (vals + 8) 32).writeU64 (vals + 16)
      (s0.readU64 (it + 40))).writeU64 (vals + 24) 1)) := fun x hx => by rw [hAf x (Or.inr (by omega)), hs0 x hx]
  have low : ∀ x : UInt64, x.toNat < vals.toNat + 32 → s1.mem x = _ := fun x hx =>
    hLf x (Or.inl (by rw [v32]; simp; omega))
  have cell : ∀ c : UInt64, c.toNat ≤ 24 → s1.readU64 (vals + c) = _ := fun c hc =>
    readU64_eq_of_memEqRange (by have := ve c (by omega); omega) fun x hx => low x (by
      unfold inSpan at hx; have := ve c (by omega); have : (8 : UInt64).toNat = 8 := rfl; omega)
  refine ⟨fun x hx => by rw [hLf x (Or.inr (by rw [v32]; omega)), hSA x hx], by rw [hLsp, hAsp], by rw [hLcpi, hAcpi],
    fun x hx => by rw [hLf x (by rw [v32]; simp; omega), hAf x (by omega)], by rw [cell 0 (by decide), hA0],
    by rw [cell 8 (by decide), hA8], by rw [cell 16 (by decide), hA16], by rw [cell 24 (by decide), hA24], ?_⟩
  intro j hj
  have hlt : 0 + j.toUInt64 < cnt := UInt64.lt_iff_toNat_lt.mpr (by
    rw [UInt64.zero_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj)
  have e := hLe (0 + j.toUInt64) UInt64.zero_le hlt
  rw [readU64_of_sameAbove hSA (haccts _ hlt)] at e
  exact e

/-- The tail writes, with the payload and its length read after them from the item table above. -/
theorem tail_eq {s1 : SvmState} {T it fp cnt : UInt64} (hT : T.toNat + 16 ≤ it.toNat) (hit : it.toNat + 48 < 2 ^ 64) :
    (((s1.writeU64 (T + 0) (fp + cnt)).writeU64 (T + 8) 2).writeU64 (T + 16)
      (((s1.writeU64 (T + 0) (fp + cnt)).writeU64 (T + 8) 2).readU64 (it + 24))).writeU64 (T + 24)
      ((((s1.writeU64 (T + 0) (fp + cnt)).writeU64 (T + 8) 2).writeU64 (T + 16)
        (((s1.writeU64 (T + 0) (fp + cnt)).writeU64 (T + 8) 2).readU64 (it + 24))).readU64 (it + 32))
    = four s1 T (fp + cnt) 2 (s1.readU64 (it + 24)) (s1.readU64 (it + 32)) := by
  have e : ∀ c : UInt64, c.toNat ≤ 40 → (it + c).toNat = it.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have t0 : (T + 0).toNat = T.toNat := by rw [UInt64.add_zero]
  have t8 : (T + 8).toNat = T.toNat + 8 := u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have t16 : (T + 16).toNat = T.toNat + 16 := u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)
  have i24 := e 24 (by decide); have i32 := e 32 (by decide)
  simp only [UInt64.reduceToNat] at i24 i32
  unfold four
  rw [keep1 (by omega) (by omega), keep1 (by omega) (by omega), keep1 (by omega) (by omega),
    keep1 (by omega) (by omega), keep1 (by omega) (by omega)]

/-- An item's entries read back in any later state `t` that agrees with the tail state below the item's end. -/
theorem item_back {t s1 : SvmState} {vals K C fp cnt PL LN : UInt64} {keyf : UInt64 → UInt64}
    (hc : cnt.toNat ≤ 32) (hv : vals.toNat + 64 + 32 * cnt.toNat < 2 ^ 64)
    (h0 : s1.readU64 (vals + 0) = K) (h8 : s1.readU64 (vals + 8) = 32) (h16 : s1.readU64 (vals + 16) = C)
    (h24 : s1.readU64 (vals + 24) = 1)
    (hacc : ∀ j : Nat, j < cnt.toNat → AccountEntry s1 (vals + 32) fp (0 + j.toUInt64) (keyf (0 + j.toUInt64)))
    (ht : ∀ x : UInt64, x.toNat < vals.toNat + 64 + 32 * cnt.toNat →
      t.mem x = (four s1 (vals + 32 + 32 * cnt) (fp + cnt) 2 PL LN).mem x) :
    t.readSliceVec vals (4 + 2 * cnt.toNat) = itemBytes t K C fp cnt PL LN keyf := by
  have c32 : (32 * cnt).toNat = 32 * cnt.toNat := by
    rw [UInt64.toNat_mul, show (32 : UInt64).toNat = 32 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have v32 : (vals + 32).toNat = vals.toNat + 32 := u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
  have vT : (vals + 32 + 32 * cnt).toNat = vals.toNat + 32 + 32 * cnt.toNat := by
    rw [u64_add_toNat_noWrap (by omega), v32, c32]
  obtain ⟨hT0, hT8, hT16, hT24, -, -, hCf⟩ := four_ok s1 (vals + 32 + 32 * cnt) (fp + cnt) 2 PL LN (by omega)
  have low : ∀ x : UInt64, x.toNat < vals.toNat + 32 + 32 * cnt.toNat → t.mem x = s1.mem x := fun x hx => by
    rw [ht x (by omega), hCf x (Or.inl (by omega))]
  have ve : ∀ c : UInt64, c.toNat ≤ 24 → (vals + c).toNat = vals.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have cell : ∀ c : UInt64, c.toNat ≤ 24 → t.readU64 (vals + c) = s1.readU64 (vals + c) := fun c hc =>
    readU64_eq_of_memEqRange (by have := ve c hc; omega) fun x hx => low x (by
      unfold inSpan at hx; have := ve c hc; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have te : ∀ c : UInt64, c.toNat ≤ 24 → (vals + 32 + 32 * cnt + c).toNat = vals.toNat + 32 + 32 * cnt.toNat + c.toNat :=
    fun c hc => by rw [u64_add_toNat_noWrap (by omega), vT]
  have tcell : ∀ c : UInt64, c.toNat ≤ 24 → t.readU64 (vals + 32 + 32 * cnt + c)
      = (four s1 (vals + 32 + 32 * cnt) (fp + cnt) 2 PL LN).readU64 (vals + 32 + 32 * cnt + c) := fun c hc =>
    readU64_eq_of_memEqRange (by have := te c hc; omega) fun x hx => ht x (by
      unfold inSpan at hx; have := te c hc; have : (8 : UInt64).toNat = 8 := rfl; omega)
  apply readSliceVec_item t vals K C fp cnt PL LN keyf hc
    (by rw [cell 0 (by decide), h0]) (by rw [cell 8 (by decide), h8]) (by rw [cell 16 (by decide), h16])
    (by rw [cell 24 (by decide), h24])
    (fun j hj => entry_keep (n := cnt.toNat) (by rw [v32]; omega) (by
      rw [UInt64.zero_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj)
      (fun x hx => low x (by rw [v32] at hx; omega)) (hacc j hj))
    (by rw [tcell 0 (by decide), hT0]) (by rw [tcell 8 (by decide), hT8]) (by rw [tcell 16 (by decide), hT16])
    (by rw [tcell 24 (by decide), hT24])

theorem tail_addr {vals cnt : UInt64} (hc : cnt.toNat ≤ 32) (hv : vals.toNat + 64 + 32 * cnt.toNat < 2 ^ 64) :
    (vals + 32 + 32 * cnt).toNat = vals.toNat + 32 + 32 * cnt.toNat ∧
    (vals + 32 + 32 * cnt + 32).toNat = vals.toNat + 64 + 32 * cnt.toNat ∧
    vals + 16 * (4 + 2 * cnt.toNat).toUInt64 = vals + 32 + 32 * cnt + 32 := by
  have c32 : (32 * cnt).toNat = 32 * cnt.toNat := by
    rw [UInt64.toNat_mul, show (32 : UInt64).toNat = 32 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have v32 : (vals + 32).toNat = vals.toNat + 32 := u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
  have vT : (vals + 32 + 32 * cnt).toNat = vals.toNat + 32 + 32 * cnt.toNat := by
    rw [u64_add_toNat_noWrap (by omega), v32, c32]
  have h2 : (vals + 32 + 32 * cnt + 32).toNat = vals.toNat + 64 + 32 * cnt.toNat := by
    rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega), vT]
    have : (32 : UInt64).toNat = 32 := rfl; omega
  refine ⟨vT, h2, ?_⟩
  apply UInt64.toNat_inj.mp
  have e1 : (4 + 2 * cnt.toNat).toUInt64.toNat = 4 + 2 * cnt.toNat := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hX : (16 * (4 + 2 * cnt.toNat).toUInt64).toNat = 16 * (4 + 2 * cnt.toNat) := by
    rw [UInt64.toNat_mul, e1, show (16 : UInt64).toNat = 16 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  rw [u64_add_toNat_noWrap (by rw [hX]; omega), hX, h2]; omega

theorem acc_step {acc cnt : UInt64} (hc : cnt.toNat ≤ 32) (h : acc.toNat + 4 + 2 * cnt.toNat < 2 ^ 64) :
    (acc + 4 + 2 * cnt).toNat = acc.toNat + 4 + 2 * cnt.toNat := by
  have h2 : (2 * cnt).toNat = 2 * cnt.toNat := by
    rw [UInt64.toNat_mul, show (2 : UInt64).toNat = 2 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have h4 : (acc + 4).toNat = acc.toNat + 4 := u64_add_toNat_noWrap (by have : (4 : UInt64).toNat = 4 := rfl; omega)
  rw [u64_add_toNat_noWrap (by rw [h4, h2]; omega), h4, h2]

/-- `batchDigestLoop` from item `i`: it returns `acc` plus the entries written, writes only `[vals, vals + 16·entries)`,
    and those entries read back as the items' messages (fields read in `s0`, which agrees with the state at or above
    `hi`). -/
theorem batchDigestLoop_ok {vals items views i k acc hi r : UInt64} {s0 s s' : SvmState}
    (hs0 : SameAbove hi s0 s) (hR : ∀ j : UInt64, i ≤ j → j < k → ItemReads s0 hi views items j)
    (hW : vals.toNat + 16 * batchEntries s0 items i (k.toNat - i.toNat) ≤ hi.toNat)
    (hacc : acc.toNat + batchEntries s0 items i (k.toNat - i.toNat) < 2 ^ 64)
    (h : batchDigestLoop vals items views i k acc s = .ok r s') :
    r.toNat = acc.toNat + batchEntries s0 items i (k.toNat - i.toNat) ∧ s'.stackSp = s.stackSp ∧
    s'.cpiHandler = s.cpiHandler ∧
    (∀ x : UInt64, (x.toNat < vals.toNat ∨ vals.toNat + 16 * batchEntries s0 items i (k.toNat - i.toNat) ≤ x.toNat) →
      s'.mem x = s.mem x) ∧
    s'.readSliceVec vals (batchEntries s0 items i (k.toNat - i.toNat))
      = batchItemsBytes s' s0 items views i (k.toNat - i.toNat) := by
  rw [batchDigestLoop] at h
  by_cases hik : i < k
  · have hit := UInt64.lt_iff_toNat_lt.mp hik
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by have := k.toNat_lt; omega)]
    have hm : k.toNat - i.toNat = (k.toNat - (i + 1).toNat) + 1 := by omega
    rw [hm] at hW hacc ⊢
    simp only [batchEntries, batchItemsBytes] at hW hacc ⊢
    obtain ⟨tbl, hcnt, htgt, haccts⟩ := hR i (UInt64.le_refl _) hik
    generalize hE : batchEntries s0 items (i + 1) (k.toNat - (i + 1).toNat) = E at hW hacc ⊢
    have f0 := field_eq (c := 0) hs0 tbl (by decide)
    have f8 := field_eq (c := 8) hs0 tbl (by decide)
    have f16 := field_eq (c := 16) hs0 tbl (by decide)
    have fv := readU64_of_sameAbove hs0 htgt
    simp only [hik, ↓reduceDIte, bind_ok_iff, viewAt, loadU64_ok_iff, storeU64_ok_iff, and_assoc, exists_and_left,
      exists_eq_left] at h
    obtain ⟨_, _, _, _, _, s1, hloop, _, _, _, _, hrest⟩ := h
    rw [f0, f8, f16, fv] at hloop
    rw [f8, f16] at hrest
    generalize hcntv : s0.readU64 (items + 48 * i + 8) = cnt at hcnt haccts hW hacc hloop hrest ⊢
    obtain ⟨hS1, hsp1, hcpi1, hf1, h0, h8, h16, h24, hacc1⟩ := head_step (E := E) hs0 tbl hcnt haccts hW hloop
    clear hloop
    have hhi := hi.toNat_lt
    obtain ⟨aT, aT32, aEq⟩ := tail_addr (vals := vals) hcnt (by omega)
    have ht1 := tbl.1; have ht2 := tbl.2
    rw [tail_eq (by omega) (by omega), readU64_of_sameAbove hS1 (above_off (m := 8) (c := 24) tbl (by decide)),
      readU64_of_sameAbove hS1 (above_off (m := 8) (c := 32) tbl (by decide))] at hrest
    obtain ⟨-, -, -, -, hCsp, hCcpi, hCf⟩ := four_ok s1 (vals + 32 + 32 * cnt) (s0.readU64 (items + 48 * i + 16) + cnt) 2
      (s0.readU64 (items + 48 * i + 24)) (s0.readU64 (items + 48 * i + 32)) (by omega)
    have hSC : SameAbove hi s0 (four s1 (vals + 32 + 32 * cnt) (s0.readU64 (items + 48 * i + 16) + cnt) 2
        (s0.readU64 (items + 48 * i + 24)) (s0.readU64 (items + 48 * i + 32))) := fun x hx => by
      rw [hCf x (Or.inr (by omega)), hS1 x hx]
    have hacc4 := acc_step (acc := acc) hcnt (by omega)
    obtain ⟨hr, hsp, hcpi, hf, hrb⟩ := batchDigestLoop_ok (vals := vals + 32 + 32 * cnt + 32) hSC
      (fun j h1 h2 => hR j (UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp h1; omega)) h2)
      (by rw [hE, aT32]; omega) (by rw [hE, hacc4]; omega) hrest
    rw [hE] at hr hf hrb
    refine ⟨by rw [hr, hacc4]; omega, by rw [hsp, hCsp, hsp1], by rw [hcpi, hCcpi, hcpi1], fun x hx => ?_, ?_⟩
    · rw [hf x (by omega), hCf x (by omega), hf1 x (by omega)]
    · rw [readSliceVec_append, aEq, hrb,
        item_back (keyf := fun j => AccountView.keyPtr (s0.readU64 (views + (s0.readU64 (items + 48 * i + 0) + 1 + j) * 8)))
        hcnt (by omega) h0 h8 h16 h24 hacc1 (fun x hx => hf x (Or.inl (by omega)))]
  · simp only [hik, ↓reduceDIte, pure_ok_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    have : k.toNat - i.toNat = 0 := by
      have : ¬ i.toNat < k.toNat := fun h => hik (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    rw [this]
    exact ⟨by simp [batchEntries], rfl, rfl, fun _ _ => rfl, rfl⟩
termination_by (k.toNat - i.toNat)
decreasing_by exact loop_dec ‹_›

/-- The batch digest's twelve header words, `[buf + 48, buf + 144)`: six (pointer, length) entries. -/
def bheader (s : SvmState) (buf progId authKey dataPtr : UInt64) : SvmState :=
  (((((((((((s.writeU64 (buf + 48) buf).writeU64 (buf + 56) 43).writeU64 (buf + 64) progId).writeU64 (buf + 72)
    32).writeU64 (buf + 80) authKey).writeU64 (buf + 88) 32).writeU64 (buf + 96) dataPtr).writeU64 (buf + 104)
    8).writeU64 (buf + 112) (dataPtr + 8)).writeU64 (buf + 120) 8).writeU64 (buf + 128)
    (dataPtr + (16 + SIG_LEN))).writeU64 (buf + 136) 1

theorem bheader_ok (s : SvmState) (buf progId authKey dataPtr : UInt64) (hB : buf.toNat + 1200 < 2 ^ 64) :
    let t := bheader s buf progId authKey dataPtr
    (∀ x : UInt64, (x.toNat < buf.toNat + 48 ∨ buf.toNat + 144 ≤ x.toNat) → t.mem x = s.mem x) ∧
    t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧
    t.readU64 (buf + 48) = buf ∧ t.readU64 (buf + 56) = 43 ∧ t.readU64 (buf + 64) = progId ∧
    t.readU64 (buf + 72) = 32 ∧ t.readU64 (buf + 80) = authKey ∧ t.readU64 (buf + 88) = 32 ∧
    t.readU64 (buf + 96) = dataPtr ∧ t.readU64 (buf + 104) = 8 ∧ t.readU64 (buf + 112) = dataPtr + 8 ∧
    t.readU64 (buf + 120) = 8 ∧ t.readU64 (buf + 128) = dataPtr + (16 + SIG_LEN) ∧ t.readU64 (buf + 136) = 1 := by
  intro t
  refine ⟨fun x hx => ?_, rfl, rfl, ?_⟩
  · simp only [t, bheader]
    simp (disch := first | assumption | decide | (simp only [UInt64.reduceToNat]; omega)) only [mem_buf_out]
  · simp (disch := first | assumption | decide) only [t, bheader, readU64_buf_ne, SvmState.readU64_writeU64_same,
      and_self]

theorem readSliceVec_bdigest (t : SvmState) (buf progId authKey dataPtr : UInt64) (E : Nat) (L : List UInt8)
    (h48 : t.readU64 (buf + 48) = buf) (h56 : t.readU64 (buf + 56) = 43) (h64 : t.readU64 (buf + 64) = progId)
    (h72 : t.readU64 (buf + 72) = 32) (h80 : t.readU64 (buf + 80) = authKey) (h88 : t.readU64 (buf + 88) = 32)
    (h96 : t.readU64 (buf + 96) = dataPtr) (h104 : t.readU64 (buf + 104) = 8)
    (h112 : t.readU64 (buf + 112) = dataPtr + 8) (h120 : t.readU64 (buf + 120) = 8)
    (h128 : t.readU64 (buf + 128) = dataPtr + (16 + SIG_LEN)) (h136 : t.readU64 (buf + 136) = 1)
    (hL : t.readSliceVec (buf + 144) E = L) :
    t.readSliceVec (buf + 48) (6 + E) = t.readBytes buf 43 ++ t.readBytes progId 32 ++ t.readBytes authKey 32
      ++ t.readBytes dataPtr 8 ++ t.readBytes (dataPtr + 8) 8 ++ t.readBytes (dataPtr + (16 + SIG_LEN)) 1 ++ L := by
  rw [readSliceVec_append]
  have e6 : buf + 48 + 16 * (6 : Nat).toUInt64 = buf + 144 := by
    simp only [show (6 : Nat).toUInt64 = 6 from rfl, UInt64.add_assoc, UInt64.reduceMul, UInt64.reduceAdd]
  rw [e6, hL]
  simp only [SvmState.readSliceVec, UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceToNat, h48, h56, h64, h72, h80,
    h88, h96, h104, h112, h120, h128, h136, List.append_assoc, List.append_nil]

/-- The bytes item `j`'s message points at lie at or above `lo`. -/
structure ItemBytesAbove (s0 : SvmState) (lo views items j : UInt64) : Prop where
  targetKey : Above lo (AccountView.keyPtr (s0.readU64 (views + s0.readU64 (items + 48 * j + 0) * 8))) 32
  countByte : Above lo (s0.readU64 (items + 48 * j + 40)) 1
  flags : Above lo (s0.readU64 (items + 48 * j + 16)) ((s0.readU64 (items + 48 * j + 8)).toNat + 2)
  payload : Above lo (s0.readU64 (items + 48 * j + 24)) (s0.readU64 (items + 48 * j + 32)).toNat
  keys : ∀ jj : UInt64, jj < s0.readU64 (items + 48 * j + 8) →
    Above lo (AccountView.keyPtr (s0.readU64 (views + (s0.readU64 (items + 48 * j + 0) + 1 + jj) * 8))) 32

theorem itemBytes_congr {lo : UInt64} {s t : SvmState} {key cp fp cnt pl ln : UInt64} {keyf : UInt64 → UInt64}
    (hst : SameAbove lo s t) (hk : Above lo key 32) (hc : Above lo cp 1) (hf : Above lo fp (cnt.toNat + 2))
    (hp : Above lo pl ln.toNat) (hkeys : ∀ jj : UInt64, jj < cnt → Above lo (keyf jj) 32) :
    itemBytes t key cp fp cnt pl ln keyf = itemBytes s key cp fp cnt pl ln keyf := by
  have hacc : accountsBytes t keyf fp 0 cnt.toNat = accountsBytes s keyf fp 0 cnt.toNat := by
    apply accountsBytes_congr
    intro i hi
    have hi64 : (0 + i.toUInt64).toNat = i := by
      rw [UInt64.zero_add, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have := hf.2; omega)
    have hlt : 0 + i.toUInt64 < cnt := UInt64.lt_iff_toNat_lt.mpr (by omega)
    exact ⟨readBytes_of_sameAbove hst (hkeys _ hlt), readBytes_of_sameAbove hst (above_off hf (by omega))⟩
  simp only [itemBytes, hacc, readBytes_of_sameAbove hst hk, readBytes_of_sameAbove hst hc, readBytes_of_sameAbove hst hp,
    readBytes_of_sameAbove hst (above_off (c := cnt) (m := 2) hf (by omega))]

theorem batchItemsBytes_congr {lo : UInt64} {s t s0 : SvmState} {items views i k : UInt64} (hst : SameAbove lo s t)
    (hB : ∀ j : UInt64, i ≤ j → j < k → ItemBytesAbove s0 lo views items j) :
    batchItemsBytes t s0 items views i (k.toNat - i.toNat) = batchItemsBytes s s0 items views i (k.toNat - i.toNat) := by
  by_cases hik : i < k
  · have hit := UInt64.lt_iff_toNat_lt.mp hik
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by have := k.toNat_lt; omega)]
    have hm : k.toNat - i.toNat = (k.toNat - (i + 1).toNat) + 1 := by omega
    obtain ⟨b1, b2, b3, b4, b5⟩ := hB i (UInt64.le_refl _) hik
    rw [hm]
    simp only [batchItemsBytes]
    rw [itemBytes_congr hst b1 b2 b3 b4 b5, batchItemsBytes_congr hst (fun j h1 h2 =>
      hB j (UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp h1; omega)) h2)]
  · have : k.toNat - i.toNat = 0 := by
      have : ¬ i.toNat < k.toNat := fun h => hik (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    rw [this]; rfl
termination_by (k.toNat - i.toNat)
decreasing_by exact loop_dec ‹_›

/-- The message a batch's signature covers, read from memory: the Rust guard's `batch_digest` input. -/
def batchMessage (s : SvmState) (progId authority dataPtr items views k : UInt64) : List UInt8 :=
  BATCH_DOMAIN ++ s.readBytes progId 32 ++ s.readBytes (AccountView.keyPtr authority) 32 ++ s.readBytes dataPtr 8
    ++ s.readBytes (dataPtr + 8) 8 ++ s.readBytes (dataPtr + (16 + SIG_LEN)) 1 ++ batchItemsBytes s s items views 0 k.toNat

/-- Above-the-stack facts the batch digest needs, for `s` and stack pointer `sp`. -/
structure BatchDigestInputs (s : SvmState) (sp out progId authority dataPtr items views k : UInt64) : Prop where
  room : 2960 ≤ sp.toNat
  progAbove : Above sp progId 32
  authAbove : Above sp (AccountView.keyPtr authority) 32
  dataAbove : Above sp dataPtr 683
  outAbove : Above sp out 32
  reads : ∀ j : UInt64, j < k → ItemReads s sp views items j
  bytes : ∀ j : UInt64, j < k → ItemBytesAbove s sp views items j
  entries : batchEntries s items 0 k.toNat ≤ 176

theorem batchDigest_core {s s2 s3 s' : SvmState} {out progId authority dataPtr items views k used : UInt64}
    (hI : BatchDigestInputs s s.stackSp out progId authority dataPtr items views k)
    (hdom : writeBatchDomain (s.stackSp - 2960) { s with stackSp := s.stackSp - 2960 } = .ok () s2)
    (hloop : batchDigestLoop (s.stackSp - 2960 + 144) items views 0 k 0
      (bheader s2 (s.stackSp - 2960) progId (AccountView.keyPtr authority) dataPtr) = .ok used s3)
    (hsha : sysSha256 (s.stackSp - 2960 + 48) (6 + used) out s3 = .ok 0 s') :
    s'.readBytes out 32 = Sha256.hash (batchMessage s progId authority dataPtr items views k)
      ∧ s'.cpiHandler = s.cpiHandler ∧ s'.stackSp = s.stackSp - 2960
      ∧ ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → ¬ inSpanNat out 32 x → s'.mem x = s.mem x := by
  obtain ⟨hroom, hProg, hAuth, hData, hOut, hReads, hBytes, hEnt⟩ := hI
  generalize hb : s.stackSp - 2960 = buf at hdom hloop hsha
  have hbuf : buf.toNat + 2960 = s.stackSp.toNat := by
    subst hb; rw [u64_sub_toNat_noWrap (by have : (2960 : UInt64).toNat = 2960 := rfl; omega)]
    have : (2960 : UInt64).toNat = 2960 := rfl; omega
  have hspl := s.stackSp.toNat_lt
  have hB : buf.toNat + 1200 < 2 ^ 64 := by omega
  have a48 : (buf + 48).toNat = buf.toNat + 48 := u64_add_toNat_noWrap (by have : (48 : UInt64).toNat = 48 := rfl; omega)
  have a144 : (buf + 144).toNat = buf.toNat + 144 :=
    u64_add_toNat_noWrap (by have : (144 : UInt64).toNat = 144 := rfl; omega)
  -- The domain.
  obtain ⟨hD, hDsp, hDcpi, hDframe⟩ := writeBatchDomain_ok hdom
  have hD2 : ∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 43 ≤ x.toNat) → s2.mem x = s.mem x := by
    intro x hx; apply hDframe; intro k hk heq; subst heq
    have hk' := UInt64.lt_iff_toNat_lt.mp hk
    have : (43 : UInt64).toNat = 43 := rfl
    have : (buf + k).toNat = buf.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    omega
  -- The header.
  obtain ⟨hHf, hHsp, hHcpi, h48, h56, h64, h72, h80, h88, h96, h104, h112, h120, h128, h136⟩ :=
    bheader_ok s2 buf progId (AccountView.keyPtr authority) dataPtr hB
  generalize hs16 : bheader s2 buf progId (AccountView.keyPtr authority) dataPtr = s16 at hloop hHf hHsp hHcpi h48 h56 h64 h72 h80 h88 h96 h104 h112 h120 h128 h136
  have hS16 : SameAbove s.stackSp s s16 := fun x hx => by rw [hHf x (by omega), hD2 x (by omega)]
  -- The items.
  have z : k.toNat - (0 : UInt64).toNat = k.toNat := by simp
  obtain ⟨hr, hLsp, hLcpi, hLf, hLrb⟩ := batchDigestLoop_ok (s0 := s) (hi := s.stackSp) hS16
    (fun j _ hj => hReads j hj) (by rw [z, a144]; omega) (by rw [z]; simp; omega) hloop
  rw [z] at hr hLf hLrb
  generalize hE : batchEntries s items 0 k.toNat = E at hr hLf hLrb hEnt
  have hS3 : SameAbove s.stackSp s s3 := fun x hx => by rw [hLf x (Or.inr (by rw [a144]; omega)), hS16 x hx]
  have below : ∀ x : UInt64, x.toNat < buf.toNat + 144 → s3.mem x = s16.mem x := fun x hx =>
    hLf x (Or.inl (by rw [a144]; exact hx))
  have cell : ∀ c : UInt64, c.toNat + 8 ≤ 144 → s3.readU64 (buf + c) = s16.readU64 (buf + c) := fun c hc => by
    have e : (buf + c).toNat = buf.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => below x
      (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hslices := readSliceVec_bdigest s3 buf progId (AccountView.keyPtr authority) dataPtr E _
    (by rw [cell 48 (by decide)]; exact h48) (by rw [cell 56 (by decide)]; exact h56)
    (by rw [cell 64 (by decide)]; exact h64) (by rw [cell 72 (by decide)]; exact h72)
    (by rw [cell 80 (by decide)]; exact h80) (by rw [cell 88 (by decide)]; exact h88)
    (by rw [cell 96 (by decide)]; exact h96) (by rw [cell 104 (by decide)]; exact h104)
    (by rw [cell 112 (by decide)]; exact h112) (by rw [cell 120 (by decide)]; exact h120)
    (by rw [cell 128 (by decide)]; exact h128) (by rw [cell 136 (by decide)]; exact h136) hLrb
  -- SHA-256 over it.
  have hn : (6 + used).toNat = 6 + E := by
    have h6 : (6 : UInt64).toNat = 6 := rfl
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have hu : used.toNat = E := by rw [hr, h0, Nat.zero_add]
    have hlt : 6 + E < 2 ^ 64 := by omega
    rw [UInt64.toNat_add, hu, h6]
    exact Nat.mod_eq_of_lt hlt
  obtain ⟨s'', hs'', hbytes, hframe⟩ := (sysSha256_spec (buf + 48) (6 + used) out s3).2
    (fun h0 => by have := hOut.1; rw [h0] at this; simp at this; try omega)
    (Or.inr fun h0 => by rw [h0] at a48; simp at a48; try omega)
    (UInt64.le_iff_toNat_le.mpr (by rw [hn]; simp; omega)) (by have := hOut.2; omega)
  rw [hs''] at hsha; cases hsha
  refine ⟨?_, ?_, ?_, fun x hx hno => ?_⟩
  · rw [hbytes, hn, hslices]
    congr 1
    have hdom43 : s3.readBytes buf 43 = BATCH_DOMAIN := by
      rw [← hD]; exact readBytes_congr (fun x hx => by
        rw [below x (by unfold inSpanNat at hx; omega), hHf x (by unfold inSpanNat at hx; omega)]) (by omega)
    have z' : k.toNat = k.toNat - (0 : UInt64).toNat := by simp
    have hitems : batchItemsBytes s3 s items views 0 k.toNat = batchItemsBytes s s items views 0 k.toNat := by
      rw [z']; exact batchItemsBytes_congr hS3 (fun j _ hj => hBytes j hj)
    simp only [batchMessage, List.append_assoc, hdom43, hitems,
      readBytes_of_sameAbove hS3 hProg, readBytes_of_sameAbove hS3 hAuth,
      readBytes_of_sameAbove hS3 (show Above s.stackSp dataPtr 8 from ⟨hData.1, by have := hData.2; omega⟩),
      readBytes_of_sameAbove hS3 (above_off (c := 8) (m := 8) hData (by decide)),
      readBytes_of_sameAbove hS3 (above_off (c := 16 + SIG_LEN) (m := 1) hData (by decide))]
  · rw [sysSha256_cpiHandler hs'', hLcpi, ← hs16]
    show s2.cpiHandler = s.cpiHandler
    rw [hDcpi]
  · rw [sysSha256_stackSp hs'', hLsp, ← hs16]
    show s2.stackSp = _
    rw [hDsp, ← hb]
  · rw [hframe x (by unfold inSpanNat at hno; omega), hS3 x hx]

/-- `batchDigest` writes, at `out`, SHA-256 of `batchMessage` over memory as it was, and changes nothing else at or
    above the stack pointer. Everything it reads lies at or above the stack pointer (`BatchDigestInputs`). -/
theorem batchDigest_ok {out progId authority dataPtr items views k : UInt64} {s s' : SvmState}
    (hI : BatchDigestInputs s s.stackSp out progId authority dataPtr items views k)
    (h : batchDigest out progId authority dataPtr items views k s = .ok () s') :
    s'.readBytes out 32 = Sha256.hash (batchMessage s progId authority dataPtr items views k)
      ∧ s'.cpiHandler = s.cpiHandler ∧ s'.stackSp = s.stackSp - 2960
      ∧ ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → ¬ inSpanNat out 32 x → s'.mem x = s.mem x := by
  unfold batchDigest at h
  simp only [bind_ok_iff, stackAlloc_ok_iff, storeU64_ok_iff, require_ok_iff, and_assoc, exists_and_left,
    exists_eq_left, MAX_BATCH, MAX_INPUT, UInt64.reduceAdd, UInt64.reduceMul, UInt64.reduceAnd, UInt64.add_assoc] at h
  obtain ⟨_, s2, hdom, _, _, _, _, _, _, _, _, _, _, _, _, used, s3, hloop, rc, _, hsha, hrc, rfl⟩ := h
  have hrc0 : rc = 0 := by simpa using hrc
  subst hrc0
  exact batchDigest_core hI hdom hloop hsha

end FalconGuardLean.Proofs
