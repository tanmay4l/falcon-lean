/-
  SHAKE256 (FIPS 202) for lean-svm: Keccak-f[1600] on a 200-byte state in memory, lane `x + 5y` at byte `8 (x + 5y)`,
  little-endian, as the standard lays it out. Ported from `solana-shake` 0.1.1 (the library the Rust Falcon verifier
  uses), with its lane complementing.
-/
import LeanSVM

open LeanSVM

namespace FalconVerifierLean.Shake

@[inline] def rotl (x n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64 - n))

/-- One Keccak-f[1600] round on the 25 lanes at `st` (lane x + 5y at st + 8(x + 5y)), round constant `rc`, using the
    280 bytes at `b`: the lanes after ρ and π at b, the column parities C at b + 200 and θ's D at b + 240. Going
    through memory keeps few values live, which lean-svm's register allocator needs. -/
@[noinline] def keccakRound (st b : Ptr) (rc : UInt64) : SolanaM Unit := do
  storeU64 b 200 ((← loadU64 st 0) ^^^ (← loadU64 st 40) ^^^ (← loadU64 st 80) ^^^ (← loadU64 st 120) ^^^ (← loadU64 st 160))
  storeU64 b 208 ((← loadU64 st 8) ^^^ (← loadU64 st 48) ^^^ (← loadU64 st 88) ^^^ (← loadU64 st 128) ^^^ (← loadU64 st 168))
  storeU64 b 216 ((← loadU64 st 16) ^^^ (← loadU64 st 56) ^^^ (← loadU64 st 96) ^^^ (← loadU64 st 136) ^^^ (← loadU64 st 176))
  storeU64 b 224 ((← loadU64 st 24) ^^^ (← loadU64 st 64) ^^^ (← loadU64 st 104) ^^^ (← loadU64 st 144) ^^^ (← loadU64 st 184))
  storeU64 b 232 ((← loadU64 st 32) ^^^ (← loadU64 st 72) ^^^ (← loadU64 st 112) ^^^ (← loadU64 st 152) ^^^ (← loadU64 st 192))
  storeU64 b 240 ((← loadU64 b 232) ^^^ rotl (← loadU64 b 208) 1)
  storeU64 b 248 ((← loadU64 b 200) ^^^ rotl (← loadU64 b 216) 1)
  storeU64 b 256 ((← loadU64 b 208) ^^^ rotl (← loadU64 b 224) 1)
  storeU64 b 264 ((← loadU64 b 216) ^^^ rotl (← loadU64 b 232) 1)
  storeU64 b 272 ((← loadU64 b 224) ^^^ rotl (← loadU64 b 200) 1)
  storeU64 b 0 ((← loadU64 st 0) ^^^ (← loadU64 b 240))
  storeU64 b 8 (rotl ((← loadU64 st 48) ^^^ (← loadU64 b 248)) 44)
  storeU64 b 16 (rotl ((← loadU64 st 96) ^^^ (← loadU64 b 256)) 43)
  storeU64 b 24 (rotl ((← loadU64 st 144) ^^^ (← loadU64 b 264)) 21)
  storeU64 b 32 (rotl ((← loadU64 st 192) ^^^ (← loadU64 b 272)) 14)
  storeU64 b 40 (rotl ((← loadU64 st 24) ^^^ (← loadU64 b 264)) 28)
  storeU64 b 48 (rotl ((← loadU64 st 72) ^^^ (← loadU64 b 272)) 20)
  storeU64 b 56 (rotl ((← loadU64 st 80) ^^^ (← loadU64 b 240)) 3)
  storeU64 b 64 (rotl ((← loadU64 st 128) ^^^ (← loadU64 b 248)) 45)
  storeU64 b 72 (rotl ((← loadU64 st 176) ^^^ (← loadU64 b 256)) 61)
  storeU64 b 80 (rotl ((← loadU64 st 8) ^^^ (← loadU64 b 248)) 1)
  storeU64 b 88 (rotl ((← loadU64 st 56) ^^^ (← loadU64 b 256)) 6)
  storeU64 b 96 (rotl ((← loadU64 st 104) ^^^ (← loadU64 b 264)) 25)
  storeU64 b 104 (rotl ((← loadU64 st 152) ^^^ (← loadU64 b 272)) 8)
  storeU64 b 112 (rotl ((← loadU64 st 160) ^^^ (← loadU64 b 240)) 18)
  storeU64 b 120 (rotl ((← loadU64 st 32) ^^^ (← loadU64 b 272)) 27)
  storeU64 b 128 (rotl ((← loadU64 st 40) ^^^ (← loadU64 b 240)) 36)
  storeU64 b 136 (rotl ((← loadU64 st 88) ^^^ (← loadU64 b 248)) 10)
  storeU64 b 144 (rotl ((← loadU64 st 136) ^^^ (← loadU64 b 256)) 15)
  storeU64 b 152 (rotl ((← loadU64 st 184) ^^^ (← loadU64 b 264)) 56)
  storeU64 b 160 (rotl ((← loadU64 st 16) ^^^ (← loadU64 b 256)) 62)
  storeU64 b 168 (rotl ((← loadU64 st 64) ^^^ (← loadU64 b 264)) 55)
  storeU64 b 176 (rotl ((← loadU64 st 112) ^^^ (← loadU64 b 272)) 39)
  storeU64 b 184 (rotl ((← loadU64 st 120) ^^^ (← loadU64 b 240)) 41)
  storeU64 b 192 (rotl ((← loadU64 st 168) ^^^ (← loadU64 b 248)) 2)
  -- χ with lane complementing (solana-shake 0.1.1, after Bertoni et al.): the lanes {1, 2, 8, 12, 17, 20} are held
  -- complemented through the rounds, which leaves 6 NOTs per round instead of 25; ι is folded into lane 0.
  let e0 ← loadU64 b 0
  let e1 ← loadU64 b 8
  let e2 ← loadU64 b 16
  let e3 ← loadU64 b 24
  let e4 ← loadU64 b 32
  storeU64 st 0 ((e0 ^^^ (e1 ||| e2)) ^^^ rc)
  storeU64 st 8 (e1 ^^^ ((e2 ^^^ 0xFFFFFFFFFFFFFFFF) ||| e3))
  storeU64 st 16 (e2 ^^^ (e3 &&& e4))
  storeU64 st 24 (e3 ^^^ (e4 ||| e0))
  storeU64 st 32 (e4 ^^^ (e0 &&& e1))
  let e0 ← loadU64 b 40
  let e1 ← loadU64 b 48
  let e2 ← loadU64 b 56
  let e3 ← loadU64 b 64
  let e4 ← loadU64 b 72
  storeU64 st 40 (e0 ^^^ (e1 ||| e2))
  storeU64 st 48 (e1 ^^^ (e2 &&& e3))
  storeU64 st 56 ((e2 ^^^ 0xFFFFFFFFFFFFFFFF) ^^^ e4 ^^^ (e3 &&& e4))
  storeU64 st 64 (e3 ^^^ (e4 ||| e0))
  storeU64 st 72 (e4 ^^^ (e0 &&& e1))
  let e0 ← loadU64 b 80
  let e1 ← loadU64 b 88
  let e2 ← loadU64 b 96
  let e3 ← loadU64 b 104
  let e4 ← loadU64 b 112
  storeU64 st 80 (e0 ^^^ (e1 ||| e2))
  storeU64 st 88 (e1 ^^^ (e2 &&& e3))
  storeU64 st 96 (e2 ^^^ e4 ^^^ (e3 &&& e4))
  storeU64 st 104 (e3 ^^^ ((e4 ||| e0) ^^^ 0xFFFFFFFFFFFFFFFF))
  storeU64 st 112 (e4 ^^^ (e0 &&& e1))
  let e0 ← loadU64 b 120
  let e1 ← loadU64 b 128
  let e2 ← loadU64 b 136
  let e3 ← loadU64 b 144
  let e4 ← loadU64 b 152
  storeU64 st 120 (e0 ^^^ (e1 &&& e2))
  storeU64 st 128 (e1 ^^^ (e2 ||| e3))
  storeU64 st 136 (e2 ^^^ ((e3 ^^^ 0xFFFFFFFFFFFFFFFF) ||| e4))
  storeU64 st 144 ((e3 ^^^ 0xFFFFFFFFFFFFFFFF) ^^^ (e4 &&& e0))
  storeU64 st 152 (e4 ^^^ (e0 ||| e1))
  let e0 ← loadU64 b 160
  let e1 ← loadU64 b 168
  let e2 ← loadU64 b 176
  let e3 ← loadU64 b 184
  let e4 ← loadU64 b 192
  storeU64 st 160 (e0 ^^^ e2 ^^^ (e1 &&& e2))
  storeU64 st 168 (e1 ^^^ ((e2 ||| e3) ^^^ 0xFFFFFFFFFFFFFFFF))
  storeU64 st 176 (e2 ^^^ (e3 &&& e4))
  storeU64 st 184 (e3 ^^^ (e4 ||| e0))
  storeU64 st 192 (e4 ^^^ (e0 &&& e1))

/-- The 24 round constants, at `t`. -/
def writeRoundConstants (t : Ptr) : SolanaM Unit := do
  storeU64 t 0 0x0000000000000001
  storeU64 t 8 0x0000000000008082
  storeU64 t 16 0x800000000000808a
  storeU64 t 24 0x8000000080008000
  storeU64 t 32 0x000000000000808b
  storeU64 t 40 0x0000000080000001
  storeU64 t 48 0x8000000080008081
  storeU64 t 56 0x8000000000008009
  storeU64 t 64 0x000000000000008a
  storeU64 t 72 0x0000000000000088
  storeU64 t 80 0x0000000080008009
  storeU64 t 88 0x000000008000000a
  storeU64 t 96 0x000000008000808b
  storeU64 t 104 0x800000000000008b
  storeU64 t 112 0x8000000000008089
  storeU64 t 120 0x8000000000008003
  storeU64 t 128 0x8000000000008002
  storeU64 t 136 0x8000000000000080
  storeU64 t 144 0x000000000000800a
  storeU64 t 152 0x800000008000000a
  storeU64 t 160 0x8000000080008081
  storeU64 t 168 0x8000000000008080
  storeU64 t 176 0x0000000080000001
  storeU64 t 184 0x8000000080008008

/-- Rounds `i..n-1` of Keccak-f[1600], with the round constants at `t` and a 280-byte work buffer at `t + 512`. -/
def roundsLoop (st t i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    keccakRound st (t + 512) (← loadU64 t (i * 8))
    roundsLoop st t (i + 1) n
  else
    return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- Complement the lanes {1, 2, 8, 12, 17, 20}: on entry to the rounds and again on exit, so callers see the plain state. -/
def complementLanes (st : Ptr) : SolanaM Unit := do
  storeU64 st 8 ((← loadU64 st 8) ^^^ 0xFFFFFFFFFFFFFFFF)
  storeU64 st 16 ((← loadU64 st 16) ^^^ 0xFFFFFFFFFFFFFFFF)
  storeU64 st 64 ((← loadU64 st 64) ^^^ 0xFFFFFFFFFFFFFFFF)
  storeU64 st 96 ((← loadU64 st 96) ^^^ 0xFFFFFFFFFFFFFFFF)
  storeU64 st 136 ((← loadU64 st 136) ^^^ 0xFFFFFFFFFFFFFFFF)
  storeU64 st 160 ((← loadU64 st 160) ^^^ 0xFFFFFFFFFFFFFFFF)

/-- Keccak-f[1600]. -/
@[inline] def permute (st t : Ptr) : SolanaM Unit := do
  complementLanes st
  roundsLoop st t 0 24
  complementLanes st

/-- XOR bytes `i..len-1` of `src` into the state. -/
def absorbLoop (st src i len : UInt64) : SolanaM Unit := do
  if h : i < len then
    storeU8 st i ((← loadU8 st i) ^^^ (← loadU8 src i))
    absorbLoop st src (i + 1) len
  else
    return ()
termination_by (len.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < len.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := len.toNat_lt; omega)]
  omega

end FalconVerifierLean.Shake
