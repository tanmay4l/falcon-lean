/-
  Falcon-512 verification for lean-svm, against a prepared public key (the NTT of h times N⁻¹ mod q, 512 little-endian
  u16, the format `solana-falcon512` writes and the guard's accounts hold). The same steps as `solana-falcon512` 0.1
  (`verify_with_prepared`), without its lazy reductions: decompress s2, hash nonce‖message to c with SHAKE256, compute
  s2·h by NTT, and accept iff ‖c − s2·h‖² + ‖s2‖² ≤ 34,034,726. Working arrays live in the program heap.
-/
import FalconVerifierLean.Shake

open LeanSVM
open FalconVerifierLean.Shake

namespace FalconVerifierLean.Falcon

def Q : UInt64 := 12289
def L2_BOUND : UInt64 := 34034726
/-- The Rust verifier's INVALID_SIGNATURE. -/
def ERR_SIG : UInt64 := Err.custom 2

/-- `Zetas` (512 coefficients mod 12289, u16 little-endian) at `p`. -/
def writeZetas (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 0x0fcb1be72a3a0001
  storeU64 p 8 0x1fdb166802d22ae8
  storeU64 p 16 0x0e25261022510dd6
  storeU64 p 24 0x16e40c7b04bc2993
  storeU64 p 32 0x2c4c25c00a4f1d2c
  storeU64 p 40 0x2549244324622dce
  storeU64 p 48 0x16c4139f1e121660
  storeU64 p 56 0x05471c8f19702301
  storeU64 p 64 0x2ceb2c462b6f090f
  storeU64 p 72 0x2ad313de0bc62380
  storeU64 p 80 0x0e8023c2254612ee
  storeU64 p 88 0x270b2bdb222012c5
  storeU64 p 96 0x2c191f212fb00c13
  storeU64 p 104 0x093e24161ce1246e
  storeU64 p 112 0x2531299e1f622b68
  storeU64 p 120 0x2d2b1dfe28c42f75
  storeU64 p 128 0x19861218112404ec
  storeU64 p 136 0x06a00594014e097a
  storeU64 p 144 0x0ca902d9232807dd
  storeU64 p 152 0x27d81c1d0cd40b41
  storeU64 p 160 0x218629221bc62193
  storeU64 p 168 0x1f7a260d2e9e0d36
  storeU64 p 176 0x1a5b00910d830e35
  storeU64 p 184 0x18ea1ce720a52556
  storeU64 p 192 0x000903fe01e024e7
  storeU64 p 200 0x0220169f0153265d
  storeU64 p 208 0x1c841b2e10b62978
  storeU64 p 216 0x2624056522011fb0
  storeU64 p 224 0x1687033b215d2c48
  storeU64 p 232 0x1c360895007609ac
  storeU64 p 240 0x095c116423210f6d
  storeU64 p 248 0x1b030b1500821eff
  storeU64 p 256 0x2bd61c1401ba0961
  storeU64 p 264 0x0ec2210803050186
  storeU64 p 272 0x164224a112fd0162
  storeU64 p 280 0x2bec0b2b26501394
  storeU64 p 288 0x1c2506601cec03f9
  storeU64 p 296 0x2a61214e2407001b
  storeU64 p 304 0x1fd2126a00f20601
  storeU64 p 312 0x2de0139b0e78258b
  storeU64 p 320 0x1f4513e0139303ea
  storeU64 p 328 0x2c96213d29ba1c91
  storeU64 p 336 0x0bab17860e3e267c
  storeU64 p 344 0x268b186a277625fb
  storeU64 p 352 0x1ddc2e6d085f2bd8
  storeU64 p 360 0x0cb02b4a149d0490
  storeU64 p 368 0x094d1abd200101ed
  storeU64 p 376 0x077805622e4e1f10
  storeU64 p 384 0x1cca2f900f4b0876
  storeU64 p 392 0x11552ffe0c4d2f61
  storeU64 p 400 0x0a9014ab134a0e34
  storeU64 p 408 0x2910067f1dd32a6f
  storeU64 p 416 0x233a0fd906990d24
  storeU64 p 424 0x1114087e1ec324e2
  storeU64 p 432 0x0a550fd527001c4f
  storeU64 p 440 0x05cc1ce22525144b
  storeU64 p 448 0x2468207725832352
  storeU64 p 456 0x0db614d40b3126bf
  storeU64 p 464 0x0c72151f27b3065e
  storeU64 p 472 0x2031273824bd2b80
  storeU64 p 480 0x23c11bba22b926a2
  storeU64 p 488 0x00f30bc8029f2449
  storeU64 p 496 0x0608277f01a41a4a
  storeU64 p 504 0x01dc0dcb13290f91
  storeU64 p 512 0x05cb171b04ef0031
  storeU64 p 520 0x18cb29d22a30263d
  storeU64 p 528 0x150728ea015e05e8
  storeU64 p 536 0x118d237f27f814f9
  storeU64 p 544 0x0a5f199a1915254f
  storeU64 p 552 0x02d300ae069d2440
  storeU64 p 560 0x0b6d015b2154284a
  storeU64 p 568 0x129207422e57230e
  storeU64 p 576 0x28ce093910130bd6
  storeU64 p 584 0x22380d6a00da0b5c
  storeU64 p 592 0x267217fe02400f7b
  storeU64 p 600 0x28f424bf27fe07a2
  storeU64 p 608 0x009c253220800f97
  storeU64 p 616 0x14d5281216f408e9
  storeU64 p 624 0x2e3c171401a20ebc
  storeU64 p 632 0x050d1d801d5b1535
  storeU64 p 640 0x028c168617d30127
  storeU64 p 648 0x249a214f0fed2051
  storeU64 p 656 0x2c4d2b872a850145
  storeU64 p 664 0x2030217104871766
  storeU64 p 672 0x0a842f5910ca0d01
  storeU64 p 680 0x063a28571c0f1749
  storeU64 p 688 0x2b511bc126061817
  storeU64 p 696 0x14b1181a0f740550
  storeU64 p 704 0x01b9039a2bdf2012
  storeU64 p 712 0x081e045810e207a6
  storeU64 p 720 0x052723b302c50fce
  storeU64 p 728 0x2cbe1850220f1090
  storeU64 p 736 0x2fc10e4802ab099b
  storeU64 p 744 0x263a247d169629e3
  storeU64 p 752 0x1a932413292e23ce
  storeU64 p 760 0x1b780efa18e21eb0
  storeU64 p 768 0x23ca1fb824991b88
  storeU64 p 776 0x0313226703f21aa5
  storeU64 p 784 0x228c12ac125a13c1
  storeU64 p 792 0x2800133005292f41
  storeU64 p 800 0x22f9185a190f02a5
  storeU64 p 808 0x0c662fcd2533052b
  storeU64 p 816 0x171226382e52062b
  storeU64 p 824 0x27b2009724ea0f75
  storeU64 p 832 0x2c160dcc2f102fc7
  storeU64 p 840 0x18892c8c1c7007a4
  storeU64 p 848 0x2bb0008e19d00d95
  storeU64 p 856 0x10742c320d6e24e5
  storeU64 p 864 0x16fe12ae1a27242c
  storeU64 p 872 0x2da408fe01f81f8c
  storeU64 p 880 0x17b40e1220112e5c
  storeU64 p 888 0x1df117bd0cbf21f1
  storeU64 p 896 0x128d1a601d4c1e8e
  storeU64 p 904 0x21342f6e1ab11161
  storeU64 p 912 0x258604a6211717e6
  storeU64 p 920 0x2be71e4915450f14
  storeU64 p 928 0x2df70879234313d7
  storeU64 p 936 0x14c3201613341f1d
  storeU64 p 944 0x1a3b07b526d92b03
  storeU64 p 952 0x2c0717252bf02247
  storeU64 p 960 0x07c306a60ded028e
  storeU64 p 968 0x2fc90c7f14561a68
  storeU64 p 976 0x21c61ada191b17f8
  storeU64 p 984 0x2941019018081354
  storeU64 p 992 0x17cd0e7e154614db
  storeU64 p 1000 0x2e83013c206d01d4
  storeU64 p 1008 0x07820f2720632810
  storeU64 p 1016 0x2b1b03cd1ac62ab2

/-- `InvZetas` (512 coefficients mod 12289, u16 little-endian) at `p`. -/
def writeInvZetas (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 0x141a203605c70001
  storeU64 p 8 0x05192d2f19991026
  storeU64 p 16 0x066e2b452386191d
  storeU64 p 24 0x222b0db009f121dc
  storeU64 p 32 0x0d00169113722aba
  storeU64 p 40 0x19a111ef1c62193d
  storeU64 p 48 0x02330b9f0bbe0ab8
  storeU64 p 56 0x12d525b20a4103b5
  storeU64 p 64 0x008c073d120302d6
  storeU64 p 72 0x0499109f06630ad0
  storeU64 p 80 0x0b9313200beb26c3
  storeU64 p 88 0x23ee005110e003e8
  storeU64 p 96 0x1d3c0de1042608f6
  storeU64 p 104 0x1d130abb0c3f2181
  storeU64 p 112 0x0c81243b1c23052e
  storeU64 p 120 0x26f2049203bb0316
  storeU64 p 128 0x11022f7f24ec14fe
  storeU64 p 136 0x20940ce01e9d26a5
  storeU64 p 144 0x26552f8b276c13cb
  storeU64 p 152 0x03b90ea42cc6197a
  storeU64 p 160 0x10510e002a9c09dd
  storeU64 p 168 0x06891f4b14d3137d
  storeU64 p 176 0x09a42eae19622de1
  storeU64 p 184 0x0b1a2e212c032ff8
  storeU64 p 192 0x0aab0f5c131a1717
  storeU64 p 200 0x21cc227e2f7015a6
  storeU64 p 208 0x22cb016309f41087
  storeU64 p 216 0x0e6e143b06df0e7b
  storeU64 p 224 0x24c0232d13e40829
  storeU64 p 232 0x28240cd92d282358
  storeU64 p 240 0x26872eb32a6d2961
  storeU64 p 248 0x2b151edd1de9167b
  storeU64 p 256 0x20701cd822362e25
  storeU64 p 264 0x15b72e5d088229f9
  storeU64 p 272 0x0bb82d6224392f0e
  storeU64 p 280 0x095f0d4814470c40
  storeU64 p 288 0x04810b4408c90fd0
  storeU64 p 296 0x29a3084e1ae2238f
  storeU64 p 304 0x094224d01b2d224b
  storeU64 p 312 0x0caf0a7e0f8a0b99
  storeU64 p 320 0x1bb60adc131f2a35
  storeU64 p 328 0x13b20901202c25ac
  storeU64 p 336 0x0b1f113e27831eed
  storeU64 p 344 0x22dd296820280cc7
  storeU64 p 352 0x0592122e298206f1
  storeU64 p 360 0x21cd1cb71b562571
  storeU64 p 368 0x00a023b400031eac
  storeU64 p 376 0x278b20b600711337
  storeU64 p 384 0x10f101b32a9f2889
  storeU64 p 392 0x2e141000154426b4
  storeU64 p 400 0x2b711b6404b72351
  storeU64 p 408 0x042927a201941225
  storeU64 p 416 0x0a06088b17970976
  storeU64 p 424 0x098521c3187b2456
  storeU64 p 432 0x137006470ec4036b
  storeU64 p 440 0x2c171c6e1c2110bc
  storeU64 p 448 0x0a7621891c660221
  storeU64 p 456 0x2a002f0f1d97102f
  storeU64 p 464 0x2fe60bfa0eb305a0
  storeU64 p 472 0x2c08131529a113dc
  storeU64 p 480 0x1c6d09b124d60415
  storeU64 p 488 0x2e9f1d040b6019bf
  storeU64 p 496 0x2e7b2cfc0ef9213f
  storeU64 p 504 0x26a02e4713ed042b
  storeU64 p 512 0x054f153b2c3404e6
  storeU64 p 520 0x07f10f9e20da287f
  storeU64 p 528 0x2e2d0f942ec5017e
  storeU64 p 536 0x1b261abb21831834
  storeU64 p 544 0x1cad17f92e7106c0
  storeU64 p 552 0x180916e615270e3b
  storeU64 p 560 0x15991bab23820038
  storeU64 p 568 0x2d732214295b283e
  storeU64 p 576 0x0dba041118dc03fa
  storeU64 p 584 0x04fe0928284c15c6
  storeU64 p 592 0x10e41ccd0feb1b3e
  storeU64 p 600 0x1c2a0cbe2788020a
  storeU64 p 608 0x20ed1abc11b8041a
  storeU64 p 616 0x181b0eea2b5b0a7b
  storeU64 p 624 0x1ea0155000930ecd
  storeU64 p 632 0x117312b515a11d74
  storeU64 p 640 0x0e10234218441210
  storeU64 p 648 0x01a50ff021ef184d
  storeU64 p 656 0x10752e092703025d
  storeU64 p 664 0x0bd515da1d531903
  storeU64 p 672 0x0b1c229303cf1f8d
  storeU64 p 680 0x226c16312f730451
  storeU64 p 688 0x285d139103751778
  storeU64 p 696 0x003a00f1223503eb
  storeU64 p 704 0x208c0b172f6a084f
  storeU64 p 712 0x29d601af09c918ef
  storeU64 p 720 0x2ad60ace0034239b
  storeU64 p 728 0x2d5c16f217a70d08
  storeU64 p 736 0x00c02ad81cd10801
  storeU64 p 744 0x1c401da71d550d75
  storeU64 p 752 0x155c2c0f0d9a2cee
  storeU64 p 760 0x14790b6810490c37
  storeU64 p 768 0x1151171f21071489
  storeU64 p 776 0x0c3306d30bee156e
  storeU64 p 784 0x061e196b0b8409c7
  storeU64 p 792 0x26662d5621b90040
  storeU64 p 800 0x1f710df217b10343
  storeU64 p 808 0x20332d3c0c4e2ada
  storeU64 p 816 0x285b1f1f2ba927e3
  storeU64 p 824 0x0fef04222c672e48
  storeU64 p 832 0x2ab1208d17e71b50
  storeU64 p 840 0x17ea09fb144004b0
  storeU64 p 848 0x18b813f207aa29c7
  storeU64 p 856 0x23001f3700a8257d
  storeU64 p 864 0x189b2b7a0e900fd1
  storeU64 p 872 0x2ebc057c047a03b4
  storeU64 p 880 0x0fb020140eb20b67
  storeU64 p 888 0x2eda182e197b2d75
  storeU64 p 896 0x1acc12a612812af4
  storeU64 p 904 0x21452e5f18ed01c5
  storeU64 p 912 0x2718190d07ef1b2c
  storeU64 p 920 0x206a0f810acf2f65
  storeU64 p 928 0x285f08030b42070d
  storeU64 p 936 0x20862dc11803098f
  storeU64 p 944 0x24a52f2722970dc9
  storeU64 p 952 0x242b1fee26c80733
  storeU64 p 960 0x0cf301aa28bf1d6f
  storeU64 p 968 0x07b70ead2ea62494
  storeU64 p 976 0x0bc129642f532d2e
  storeU64 p 984 0x0ab216ec166725a2
  storeU64 p 992 0x1b0808090c821e74
  storeU64 p 1000 0x2a192ea307171afa
  storeU64 p 1008 0x09c405d1062f1736
  storeU64 p 1016 0x2fd02b1218e62a36

/-! ### NTT mod 12289 (negacyclic, twiddles ψ^bitrev(k)) -/

/-- Cooley-Tukey butterflies on the pairs (p, p + d) for steps i in [i, n), p advancing 2 bytes a step, twiddle `z`. -/
def ctLoop (p d z i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    let a := (← loadU16 p 0).toUInt64
    let t := z * (← loadU16 p d).toUInt64 % Q
    storeU16 p 0 ((a + t) % Q).toUInt16
    storeU16 p d ((a + Q - t) % Q).toUInt16
    ctLoop (p + 2) d z (i + 1) n
  else
    return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- Blocks i in [i, n) of a forward level with half-length `len`: block i starts at 2·len·i, twiddle zetas[n + i]. -/
def ctBlocks (r zt len i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    let z := (← loadU16 zt (2 * (n + i))).toUInt64
    ctLoop (r + 4 * len * i) (2 * len) z 0 len
    ctBlocks r zt len (i + 1) n
  else
    return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- The last forward level (half-length 1): pairs (p, p + 2) for blocks i in [i, n), twiddle zetas[n + i] read at `zp`. -/
def ctPairs (p zp i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    let z := (← loadU16 zp 0).toUInt64
    let a := (← loadU16 p 0).toUInt64
    let t := z * (← loadU16 p 2).toUInt64 % Q
    storeU16 p 0 ((a + t) % Q).toUInt16
    storeU16 p 2 ((a + Q - t) % Q).toUInt16
    ctPairs (p + 4) (zp + 2) (i + 1) n
  else
    return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- Forward levels i in [i, n): level i has 2^i blocks of half-length 256 >> i. -/
def nttLevels (r zt i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    if i == 8 then ctPairs r (zt + 512) 0 256 else ctBlocks r zt (256 >>> i) 0 (1 <<< i)
    nttLevels r zt (i + 1) n
  else
    return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- Gentleman-Sande butterflies on the pairs (p, p + d) for steps i in [i, n), p advancing 2 bytes a step, twiddle `z`. -/
def gsLoop (p d z i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    let u := (← loadU16 p 0).toUInt64
    let v := (← loadU16 p d).toUInt64
    storeU16 p 0 ((u + v) % Q).toUInt16
    storeU16 p d ((u + Q - v) * z % Q).toUInt16
    gsLoop (p + 2) d z (i + 1) n
  else
    return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- Blocks i in [i, n) of an inverse level with half-length `len`, twiddle invZetas[n + i]. -/
def gsBlocks (r zi len i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    let z := (← loadU16 zi (2 * (n + i))).toUInt64
    gsLoop (r + 4 * len * i) (2 * len) z 0 len
    gsBlocks r zi len (i + 1) n
  else
    return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- The first inverse level (half-length 1): pairs (p, p + 2) for blocks i in [i, n), twiddle invZetas[n + i] at `zp`. -/
def gsPairs (p zp i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    let z := (← loadU16 zp 0).toUInt64
    let u := (← loadU16 p 0).toUInt64
    let v := (← loadU16 p 2).toUInt64
    storeU16 p 0 ((u + v) % Q).toUInt16
    storeU16 p 2 ((u + Q - v) * z % Q).toUInt16
    gsPairs (p + 4) (zp + 2) (i + 1) n
  else
    return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- Inverse levels i in [i, n): level i has half-length 1 << i and 256 >> i blocks; no final N⁻¹ (it is in the key). -/
def inttLevels (r zi i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    if i == 0 then gsPairs r (zi + 512) 0 256 else gsBlocks r zi (1 <<< i) 0 (256 >>> i)
    inttLevels r zi (i + 1) n
  else
    return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- Check the prepared key's coefficients are below q: steps i in [i, n), `key` advancing 2 bytes a step. -/
def keyCheckLoop (key i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    SolanaM.require ((← loadU16 key 0).toUInt64 < Q) Err.invalidAccountData
    keyCheckLoop (key + 2) (i + 1) n
  else
    return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- Pointwise product r · key mod q: steps i in [i, n), both advancing 2 bytes a step. -/
def mulLoop (r key i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    storeU16 r 0 ((← loadU16 r 0).toUInt64 * (← loadU16 key 0).toUInt64 % Q).toUInt16
    mulLoop (r + 2) (key + 2) (i + 1) n
  else
    return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-! ### Hash to point -/

/-- Read rate bytes 2i, 2i+1 (big-endian) for i in [i, n) as candidates; keep those below 5q, mod q, into `c` until 512. -/
def sampleLoop (st c i n cnt : UInt64) : SolanaM UInt64 := do
  if h : i < n then
    let w := (← loadU8 st (2 * i)).toUInt64 * 256 + (← loadU8 st (2 * i + 1)).toUInt64
    let take := w < 61445 && cnt < 512
    if take then
      storeU16 c (2 * cnt) (w % Q).toUInt16
    sampleLoop st c (i + 1) n (if take then cnt + 1 else cnt)
  else
    return cnt
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- Squeeze blocks i in [i, n) while fewer than 512 coefficients are in. -/
def squeezeSample (st t c i n cnt : UInt64) : SolanaM UInt64 := do
  if h : i < n then
    if cnt < 512 then
      permute st t
      let more ← sampleLoop st c 0 68 cnt
      squeezeSample st t c (i + 1) n more
    else
      return cnt
  else
    return cnt
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- c = HashToPoint(nonce ‖ message), the 40-byte nonce and 32-byte message being one SHAKE256 block. -/
def hashToPoint (st t c nonce msg : UInt64) : SolanaM Unit := do
  memset st 0 200
  absorbLoop st nonce 0 40
  absorbLoop (st + 40) msg 0 32
  storeU8 st 72 ((← loadU8 st 72) ^^^ 0x1F)
  storeU8 st 135 ((← loadU8 st 135) ^^^ 0x80)
  let cnt ← squeezeSample st t c 0 32 0
  SolanaM.require (cnt == 512) ERR_SIG

/-! ### Signature decompression (state at `v`: accumulator, bits left, next byte, sum of s2²) -/

/-- Shift the next signature byte into the accumulator. -/
def pullByte (sig sigLen v : UInt64) : SolanaM Unit := do
  let idx ← loadU64 v 16
  SolanaM.require (idx < sigLen) ERR_SIG
  storeU64 v 0 (((← loadU64 v 0) <<< 8) ||| (← loadU8 sig idx).toUInt64)
  storeU64 v 16 (idx + 1)

/-- The unary high part: one bit per round until a 1, adding 128 per 0; m reaching 2048 fails. -/
def unaryLoop (sig sigLen v m i n : UInt64) : SolanaM UInt64 := do
  if h : i < n then
    if (← loadU64 v 8) == 0 then
      pullByte sig sigLen v
      storeU64 v 8 8
    let left := (← loadU64 v 8) - 1
    storeU64 v 8 left
    if ((← loadU64 v 0) >>> left) &&& 1 != 0 then
      return m
    else
      SolanaM.require (m + 128 < 2048) ERR_SIG
      unaryLoop sig sigLen v (m + 128) (i + 1) n
  else
    SolanaM.fail ERR_SIG
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- Coefficients i in [i, n) of s2, into `r` mod q, their squares added at v + 24. -/
def decompressLoop (sig sigLen v r i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    pullByte sig sigLen v
    let b := (← loadU64 v 0) >>> (← loadU64 v 8)
    let s := b &&& 128
    let m ← unaryLoop sig sigLen v (b &&& 127) 0 17
    SolanaM.require (!(s != 0 && m == 0)) ERR_SIG
    storeU16 r (2 * i) (if s != 0 then Q - m else m).toUInt16
    storeU64 v 24 ((← loadU64 v 24) + m * m)
    decompressLoop sig sigLen v r (i + 1) n
  else
    return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- Bytes i in [i, n) of the signature are zero padding. -/
def zeroLoop (sig i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    SolanaM.require ((← loadU8 sig i) == 0) ERR_SIG
    zeroLoop sig (i + 1) n
  else
    return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- Σ of the centered (c − r mod q)² over steps i in [i, n), both advancing 2 bytes a step, added to `acc`. -/
def normLoop (r c i n acc : UInt64) : SolanaM UInt64 := do
  if _h : i < n then
    let s1 := ((← loadU16 c 0).toUInt64 + Q - (← loadU16 r 0).toUInt64) % Q
    let s1c := if s1 > 6144 then Q - s1 else s1
    normLoop (r + 2) (c + 2) (i + 1) n (acc + s1c * s1c)
  else
    return acc
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp ‹i < n›
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-! ### Verify -/

/-- The heap: c, r (s2 → NTT → product → inverse), the two twiddle tables, the SHAKE state and round constants, and
    the decompression state. -/
def HEAP : UInt64 := 0x300000000

/-- Verify the 666-byte signature `sig` (header 0x39, 40-byte nonce, compressed s2) on the 32-byte `msg` against the
    prepared key at `key`; fails with ERR_SIG if it does not verify. -/
def verify (key sig msg : UInt64) : SolanaM Unit := do
  let c := HEAP
  let r := HEAP + 1024
  let zt := HEAP + 2048
  let zi := HEAP + 3072
  let st := HEAP + 4096
  let t := HEAP + 4296
  let v := HEAP + 4488
  SolanaM.require ((← loadU8 sig 0) == 0x39) ERR_SIG
  storeU64 v 0 0
  storeU64 v 8 0
  storeU64 v 16 0
  storeU64 v 24 0
  decompressLoop (sig + 41) 625 v r 0 512
  SolanaM.require (((← loadU64 v 0) &&& ((1 <<< (← loadU64 v 8)) - 1)) == 0) ERR_SIG
  zeroLoop (sig + 41) (← loadU64 v 16) 625
  writeRoundConstants t
  hashToPoint st t c (sig + 1) msg
  writeZetas zt
  writeInvZetas zi
  nttLevels r zt 0 9
  mulLoop r key 0 512
  inttLevels r zi 0 9
  let norm ← normLoop r c 0 512 0
  SolanaM.require (norm + (← loadU64 v 24) <= L2_BOUND) ERR_SIG

/-! ### Preparing a public key -/

def N_INV : UInt64 := 12265

/-- Coefficients i in [i, n) of the wire key's 896 data bytes at `kb` (14 bits each, big-endian), into `r`; each must
    be below q. Reads up to two bytes past the 896 (masked off), so the caller leaves a byte there. -/
def decodeKeyLoop (kb r i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    let bit := 14 * i
    let pos := bit / 8
    let w := (((← loadU8 kb pos).toUInt64 <<< 16) ||| ((← loadU8 kb (pos + 1)).toUInt64 <<< 8)
      ||| (← loadU8 kb (pos + 2)).toUInt64) >>> (10 - bit % 8) &&& 0x3FFF
    SolanaM.require (w < Q) Err.invalidInstructionData
    storeU16 r (2 * i) w.toUInt16
    decodeKeyLoop kb r (i + 1) n
  else
    return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- out[i] = r[i] · N⁻¹ mod q for i in [i, n). -/
def scaleLoop (r out i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    storeU16 out (2 * i) ((← loadU16 r (2 * i)).toUInt64 * N_INV % Q).toUInt16
    scaleLoop r out (i + 1) n
  else
    return ()
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- Prepare the 897-byte wire key at `wire` (header 0x09) into the 1,024 bytes at `out`: NTT(h) · N⁻¹ mod q. -/
def prepareKey (wire out : UInt64) : SolanaM Unit := do
  let r := HEAP + 1024
  let zt := HEAP + 2048
  SolanaM.require ((← loadU8 wire 0) == 0x09) Err.invalidInstructionData
  decodeKeyLoop (wire + 1) r 0 512
  writeZetas zt
  nttLevels r zt 0 9
  scaleLoop r out 0 512

end FalconVerifierLean.Falcon
