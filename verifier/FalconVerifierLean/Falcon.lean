/-
  Falcon-512 verification for lean-svm, against a prepared public key (the NTT of h times N⁻¹ mod q, 512 little-endian
  u16, the format `solana-falcon512` writes and the guard's accounts hold). The same steps as `solana-falcon512` 0.1
  (`verify_with_prepared`), with lazily reduced NTTs as it has: decompress s2, hash nonce‖message to c with SHAKE256,
  compute s2·h by NTT, and accept iff ‖c − s2·h‖² + ‖s2‖² ≤ 34,034,726. Working arrays live in the program heap.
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

/-! ### NTT mod 12289 (negacyclic, twiddles ψ^bitrev(k))

The working polynomial holds 64-bit coefficients, kept lazily unreduced: every value equals the exact one mod q, and
only products are reduced. Forward (Cooley-Tukey): t = z·b mod q, then a + t and a + q − t; inputs are below q, so after
the 9 levels every value is below 10q. Inverse (Gentleman-Sande): u + v, and (u + 256q − v)·z mod q; inputs below q,
level k's values are below 2^k·q, so v ≤ 256q and the outputs stay below 512q. -/

/-- A multiple of q above every inverse-NTT subtrahend. -/
def GS_OFF : UInt64 := 256 * 12289
/-- A multiple of q above every inverse-NTT output. -/
def NORM_OFF : UInt64 := 512 * 12289

/-- Cooley-Tukey butterflies on the pairs (p, q), two per step for `k` steps, both advancing 16 bytes a step, twiddle
    `z`. -/
def ctLoop (p q z k : UInt64) : SolanaM Unit := do
  if h : k = 0 then
    return ()
  else
    let a := (← loadU64 p 0)
    let t := z * (← loadU64 q 0) % Q
    storeU64 p 0 (a + t)
    storeU64 q 0 (a + Q - t)
    let a2 := (← loadU64 p 8)
    let t2 := z * (← loadU64 q 8) % Q
    storeU64 p 8 (a2 + t2)
    storeU64 q 8 (a2 + Q - t2)
    ctLoop (p + 16) (q + 16) z (k - 1)
termination_by k.toNat
decreasing_by
  have hk : k.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
  have hle : (1 : UInt64) ≤ k := by rw [UInt64.le_iff_toNat_le]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ hle]; simp; omega

/-- As `ctLoop`, four butterflies per step, both pointers advancing 32 bytes a step. -/
def ctLoop4 (p q z k : UInt64) : SolanaM Unit := do
  if h : k = 0 then
    return ()
  else
    let a_0 := (← loadU64 p 0)
    let t_0 := z * (← loadU64 q 0) % Q
    storeU64 p 0 (a_0 + t_0)
    storeU64 q 0 (a_0 + Q - t_0)
    let a_1 := (← loadU64 p 8)
    let t_1 := z * (← loadU64 q 8) % Q
    storeU64 p 8 (a_1 + t_1)
    storeU64 q 8 (a_1 + Q - t_1)
    let a_2 := (← loadU64 p 16)
    let t_2 := z * (← loadU64 q 16) % Q
    storeU64 p 16 (a_2 + t_2)
    storeU64 q 16 (a_2 + Q - t_2)
    let a_3 := (← loadU64 p 24)
    let t_3 := z * (← loadU64 q 24) % Q
    storeU64 p 24 (a_3 + t_3)
    storeU64 q 24 (a_3 + Q - t_3)
    ctLoop4 (p + 32) (q + 32) z (k - 1)
termination_by k.toNat
decreasing_by
  have hk : k.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
  have hle : (1 : UInt64) ≤ k := by rw [UInt64.le_iff_toNat_le]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ hle]; simp; omega

/-- Blocks i in [i, n) of a forward level with half-length `len`: block i starts at 2·len·i, twiddle zetas[n + i]. -/
def ctBlocks (r zt len i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    let z := (← loadU16 zt (2 * (n + i))).toUInt64
    if len == 2 then ctLoop (r + 16 * len * i) (r + 16 * len * i + 8 * len) z 1
    else ctLoop4 (r + 16 * len * i) (r + 16 * len * i + 8 * len) z (len >>> 2)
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

/-- The last forward level (half-length 1): pairs (p, p + 8) for blocks i in [i, n), twiddle zetas[n + i] read at `zp`. -/
def ctPairs (p zp i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    let z := (← loadU16 zp 0).toUInt64
    let a := (← loadU64 p 0)
    let t := z * (← loadU64 p 8) % Q
    storeU64 p 0 (a + t)
    storeU64 p 8 (a + Q - t)
    ctPairs (p + 16) (zp + 2) (i + 1) n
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

/-- Gentleman-Sande butterflies on the pairs (p, q), two per step for `k` steps, both advancing 16 bytes a step, twiddle
    `z`. -/
def gsLoop (p q z k : UInt64) : SolanaM Unit := do
  if h : k = 0 then
    return ()
  else
    let u := (← loadU64 p 0)
    let v := (← loadU64 q 0)
    storeU64 p 0 (u + v)
    storeU64 q 0 ((u + GS_OFF - v) * z % Q)
    let u2 := (← loadU64 p 8)
    let v2 := (← loadU64 q 8)
    storeU64 p 8 (u2 + v2)
    storeU64 q 8 ((u2 + GS_OFF - v2) * z % Q)
    gsLoop (p + 16) (q + 16) z (k - 1)
termination_by k.toNat
decreasing_by
  have hk : k.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
  have hle : (1 : UInt64) ≤ k := by rw [UInt64.le_iff_toNat_le]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ hle]; simp; omega

/-- As `gsLoop`, four butterflies per step, both pointers advancing 32 bytes a step. -/
def gsLoop4 (p q z k : UInt64) : SolanaM Unit := do
  if h : k = 0 then
    return ()
  else
    let u_0 := (← loadU64 p 0)
    let v_0 := (← loadU64 q 0)
    storeU64 p 0 (u_0 + v_0)
    storeU64 q 0 ((u_0 + GS_OFF - v_0) * z % Q)
    let u_1 := (← loadU64 p 8)
    let v_1 := (← loadU64 q 8)
    storeU64 p 8 (u_1 + v_1)
    storeU64 q 8 ((u_1 + GS_OFF - v_1) * z % Q)
    let u_2 := (← loadU64 p 16)
    let v_2 := (← loadU64 q 16)
    storeU64 p 16 (u_2 + v_2)
    storeU64 q 16 ((u_2 + GS_OFF - v_2) * z % Q)
    let u_3 := (← loadU64 p 24)
    let v_3 := (← loadU64 q 24)
    storeU64 p 24 (u_3 + v_3)
    storeU64 q 24 ((u_3 + GS_OFF - v_3) * z % Q)
    gsLoop4 (p + 32) (q + 32) z (k - 1)
termination_by k.toNat
decreasing_by
  have hk : k.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
  have hle : (1 : UInt64) ≤ k := by rw [UInt64.le_iff_toNat_le]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ hle]; simp; omega

/-- Blocks i in [i, n) of an inverse level with half-length `len`, twiddle invZetas[n + i]. -/
def gsBlocks (r zi len i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    let z := (← loadU16 zi (2 * (n + i))).toUInt64
    if len == 2 then gsLoop (r + 16 * len * i) (r + 16 * len * i + 8 * len) z 1
    else gsLoop4 (r + 16 * len * i) (r + 16 * len * i + 8 * len) z (len >>> 2)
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


/-- Inverse levels i in [i, n) from 1: level i has half-length 1 << i and 256 >> i blocks (level 0 is in `pairMulLoop`,
    level 8 in `lastNormLoop`); no final N⁻¹ (it is in the key). -/
def inttLevels (r zi i n : UInt64) : SolanaM Unit := do
  if h : i < n then
    gsBlocks r zi (1 <<< i) 0 (256 >>> i)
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


/-- The last forward level, the product with the prepared key and the first inverse level, in one pass over the `k`
    pairs (p, p + 8): forward twiddle at `zp`, inverse twiddle at zp + 1024 (both tables advancing 2 bytes a pair),
    key coefficients at `kp` (4 bytes a pair). Inputs are below 9q, so the products fit; outputs are below 2q and q,
    as the separate passes gave. -/
def pairMulLoop (p kp zp k : UInt64) : SolanaM Unit := do
  if h : k = 0 then
    return ()
  else
    let a ← loadU64 p 0
    let t := (← loadU16 zp 0).toUInt64 * (← loadU64 p 8) % Q
    let y0 := (a + t) * (← loadU16 kp 0).toUInt64 % Q
    let y1 := (a + Q - t) * (← loadU16 kp 2).toUInt64 % Q
    storeU64 p 0 (y0 + y1)
    storeU64 p 8 ((y0 + Q - y1) * (← loadU16 zp 1024).toUInt64 % Q)
    pairMulLoop (p + 16) (kp + 4) (zp + 2) (k - 1)
termination_by k.toNat
decreasing_by
  have hk : k.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
  have hle : (1 : UInt64) ≤ k := by rw [UInt64.le_iff_toNat_le]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ hle]; simp; omega

/-- The last inverse level (one block of half-length 256, twiddle `z`) and the norm of s1 = c − (that output) mod q,
    in one pass over j in the `k` steps left: r[j] at `p`, r[j + 256] at p + 2048, c[j] at `cp`, c[j + 256] at
    cp + 512. Returns `acc` plus the sum of the centered squares. -/
def lastNormLoop (p cp z k acc : UInt64) : SolanaM UInt64 := do
  if h : k = 0 then
    return acc
  else
    let u ← loadU64 p 0
    let v ← loadU64 p 2048
    let s0 := ((← loadU16 cp 0).toUInt64 + NORM_OFF - (u + v)) % Q
    let s1 := ((← loadU16 cp 512).toUInt64 + Q - (u + GS_OFF - v) * z % Q) % Q
    let c0 := if s0 > 6144 then Q - s0 else s0
    let c1 := if s1 > 6144 then Q - s1 else s1
    lastNormLoop (p + 8) (cp + 2) z (k - 1) (acc + c0 * c0 + c1 * c1)
termination_by k.toNat
decreasing_by
  have hk : k.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
  have hle : (1 : UInt64) ≤ k := by rw [UInt64.le_iff_toNat_le]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ hle]; simp; omega

/-! ### Hash to point -/

/-- Where c is: its 512 coefficients, kept below 5q but not reduced (the norm reduces them). -/
def CEND : UInt64 := 0x300000000 + 1024

/-- One candidate: keep the big-endian pair `w` if it is below 5q and c is not full; returns the next write position. -/
@[inline] def keep (cp w : UInt64) : SolanaM UInt64 := do
  if w < 61445 && cp < CEND then
    storeU16 cp 0 w.toUInt16
    return cp + 2
  else
    return cp

/-- `k` rate lanes from `lp`, four big-endian 16-bit candidates per lane; returns the write position. -/
def sampleLanes (lp cp k : UInt64) : SolanaM UInt64 := do
  if h : k = 0 then
    return cp
  else
    let lane ← loadU64 lp 0
    let cp ← keep cp (((lane &&& (0xFF : UInt64)) <<< (8 : UInt64)) ||| ((lane >>> (8 : UInt64)) &&& (0xFF : UInt64)))
    let cp ← keep cp (((lane >>> (8 : UInt64)) &&& (0xFF00 : UInt64)) ||| ((lane >>> (24 : UInt64)) &&& (0xFF : UInt64)))
    let cp ← keep cp (((lane >>> (24 : UInt64)) &&& (0xFF00 : UInt64)) ||| ((lane >>> (40 : UInt64)) &&& (0xFF : UInt64)))
    let cp ← keep cp (((lane >>> (40 : UInt64)) &&& (0xFF00 : UInt64)) ||| (lane >>> (56 : UInt64)))
    sampleLanes (lp + 8) cp (k - 1)
termination_by k.toNat
decreasing_by
  have hk : k.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
  have hle : (1 : UInt64) ≤ k := by rw [UInt64.le_iff_toNat_le]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ hle]; simp; omega

/-- Squeeze blocks i in [i, n) while c is not full; returns the write position. -/
def squeezeSample (st t cp i n : UInt64) : SolanaM UInt64 := do
  if h : i < n then
    if cp < CEND then
      permute st t
      let more ← sampleLanes st cp 17
      squeezeSample st t more (i + 1) n
    else
      return cp
  else
    return cp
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
  let cp ← squeezeSample st t c 0 32
  SolanaM.require (cp == CEND) ERR_SIG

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

/-! ### Signature decompression

The compressed s2 is first copied to `SIGBUF`, followed by 8 zero bytes. A read past its end gets zeros, so the unary
part never ends and m reaches 2048: any decoding that reads past the end fails, without a bounds check per read. Each coefficient is a sign bit, 7 low bits and
a unary high part (zeros, then a one). The bit reader keeps `left` (0..7) unread bits in the low end of `acc`; the
unary part is resolved with `MSB`, the highest set bit of each byte, instead of a loop per bit. -/

def SIGBUF : UInt64 := 0x300000000 + 8448
def SIGEND : UInt64 := 0x300000000 + 8448 + 625
def MSB : UInt64 := 0x300000000 + 8192
def RBUF : UInt64 := 0x300000000 + 1024
def VSTATE : UInt64 := 0x300000000 + 8160

/-- Highest set bit of each byte 1..255 (entry 0 unused), at `t`. -/
def writeMsbTable (t : Ptr) : SolanaM Unit := do
  storeU64 t 0 0x0202020201010000
  storeU64 t 8 0x0303030303030303
  storeU64 t 16 0x0404040404040404
  storeU64 t 24 0x0404040404040404
  storeU64 t 32 0x0505050505050505
  storeU64 t 40 0x0505050505050505
  storeU64 t 48 0x0505050505050505
  storeU64 t 56 0x0505050505050505
  storeU64 t 64 0x0606060606060606
  storeU64 t 72 0x0606060606060606
  storeU64 t 80 0x0606060606060606
  storeU64 t 88 0x0606060606060606
  storeU64 t 96 0x0606060606060606
  storeU64 t 104 0x0606060606060606
  storeU64 t 112 0x0606060606060606
  storeU64 t 120 0x0606060606060606
  storeU64 t 128 0x0707070707070707
  storeU64 t 136 0x0707070707070707
  storeU64 t 144 0x0707070707070707
  storeU64 t 152 0x0707070707070707
  storeU64 t 160 0x0707070707070707
  storeU64 t 168 0x0707070707070707
  storeU64 t 176 0x0707070707070707
  storeU64 t 184 0x0707070707070707
  storeU64 t 192 0x0707070707070707
  storeU64 t 200 0x0707070707070707
  storeU64 t 208 0x0707070707070707
  storeU64 t 216 0x0707070707070707
  storeU64 t 224 0x0707070707070707
  storeU64 t 232 0x0707070707070707
  storeU64 t 240 0x0707070707070707
  storeU64 t 248 0x0707070707070707

/-- The unary part once the unread bits of the current byte are all zero: whole bytes from `p` (`k` read so far), `m`
    the value so far. Fails if m would reach 2048. Returns m ||| hb <<< 16 ||| bytes read <<< 24, hb being the
    position of the terminating 1 in the last byte read, that is the bits it leaves unread. -/
def unaryBytes (p m k : UInt64) : SolanaM UInt64 := do
  if h : k < 3 then
    let byte := (← loadU8 p 0).toUInt64
    if byte == 0 then
      SolanaM.require (m + 1024 < 2048) ERR_SIG
      unaryBytes (p + 1) (m + 1024) (k + 1)
    else
      let hb := (← loadU8 MSB byte).toUInt64
      let m2 := m + 128 * (7 - hb)
      SolanaM.require (m2 < 2048) ERR_SIG
      return m2 ||| (hb <<< 16) ||| ((k + 1) <<< 24)
  else
    SolanaM.fail ERR_SIG
termination_by (3 - k.toNat)
decreasing_by
  have hlt : k.toNat < 3 := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (k + 1).toNat = k.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

def REND : UInt64 := 0x300000000 + 5120

/-- Coefficients of s2 from `rp` to `REND` (8 bytes each, mod q); the reader is at `p` with `left` bits in `acc`, and
    `sum` is the sum of the squares so far. A coefficient is m, or q - m when its sign bit is set; a negative zero
    fails. At the end the unread bits and the rest of the buffer must be zero, and the sum is stored
    at VSTATE + 24. -/
def decodeLoop (p acc left rp sum : UInt64) : SolanaM Unit := do
  if h : rp < REND then
    let a := (acc <<< 8) ||| (← loadU8 p 0).toUInt64
    let b := a >>> left
    let window := a &&& ((1 <<< left) - 1)
    if window != 0 then
      let hb := (← loadU8 MSB window).toUInt64
      let m := (b &&& 127) + ((left - 1 - hb) <<< (7 : UInt64))
      if b &&& 128 != 0 then
        SolanaM.require (m != 0) ERR_SIG
        storeU64 rp 0 (Q - m)
      else
        storeU64 rp 0 m
      decodeLoop (p + 1) a hb (rp + 8) (sum + m * m)
    else
      let r ← unaryBytes (p + 1) ((b &&& 127) + (left <<< (7 : UInt64))) 0
      let m := r &&& 0xFFFF
      let k := r >>> 24
      if b &&& 128 != 0 then
        SolanaM.require (m != 0) ERR_SIG
        storeU64 rp 0 (Q - m)
      else
        storeU64 rp 0 m
      decodeLoop (p + 1 + k) (← loadU8 p k).toUInt64 ((r >>> 16) &&& 0xFF) (rp + 8) (sum + m * m)
  else
    SolanaM.require (p <= SIGEND && (acc &&& ((1 <<< left) - 1)) == 0) ERR_SIG
    zeroLoop SIGBUF (p - SIGBUF) 625
    storeU64 VSTATE 24 sum
termination_by (REND.toNat - rp.toNat)
decreasing_by
  all_goals
    have hlt : rp.toNat < REND.toNat := UInt64.lt_iff_toNat_lt.mp h
    have hR : REND.toNat = 12884907008 := by decide
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hadd : (rp + 8).toNat = rp.toNat + 8 := by
      rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
    omega


/-! ### Verify -/

/-- The heap, from 0x300000000: c (+0, 512 × u16, from SHAKE), r (+1024, 512 × u64: s2 → NTT → product → inverse),
    the twiddle tables (+5120 forward, +6144 inverse), the Keccak state (+7168), its round constants (+7368) and work
    buffer (+7880, 280 bytes), the decoder state (VSTATE, +8160), its bit table (MSB, +8192), the copied signature
    (SIGBUF, +8448, 625 bytes and 8 zero bytes), and the stage instruction's prepared key (PREP_OUT, +9216). -/
def HEAP : UInt64 := 0x300000000

/-- Verify the 666-byte signature `sig` (header 0x39, 40-byte nonce, compressed s2) on the 32-byte `msg` against the
    prepared key at `key`; fails with ERR_SIG if it does not verify. -/
def verify (key sig msg : UInt64) : SolanaM Unit := do
  let c := HEAP
  let r := RBUF
  let zt := HEAP + 5120
  let zi := HEAP + 6144
  let st := HEAP + 7168
  let t := HEAP + 7368
  let v := VSTATE
  SolanaM.require ((← loadU8 sig 0) == 0x39) ERR_SIG
  memcpy SIGBUF (sig + 41) 625
  storeU64 SIGEND 0 0
  writeMsbTable MSB
  decodeLoop SIGBUF 0 0 RBUF 0
  writeRoundConstants t
  hashToPoint st t c (sig + 1) msg
  writeZetas zt
  writeInvZetas zi
  nttLevels r zt 0 8
  pairMulLoop r key (zt + 512) 256
  inttLevels r zi 1 8
  let norm ← lastNormLoop r c (← loadU16 zi 2).toUInt64 256 0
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
    storeU64 r (8 * i) w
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
    storeU16 out (2 * i) ((← loadU64 r (8 * i)) * N_INV % Q).toUInt16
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

/-- Where the stage instruction has the prepared key written: after everything verify uses. -/
def PREP_OUT : UInt64 := 0x300000000 + 9216

/-- Prepare the 897-byte wire key at `wire` (header 0x09) into the 1,024 bytes at `out`: NTT(h) · N⁻¹ mod q. -/
def prepareKey (wire out : UInt64) : SolanaM Unit := do
  let r := HEAP + 1024
  let zt := HEAP + 5120
  SolanaM.require ((← loadU8 wire 0) == 0x09) Err.invalidInstructionData
  decodeKeyLoop (wire + 1) r 0 512
  writeZetas zt
  nttLevels r zt 0 9
  scaleLoop r out 0 512

end FalconVerifierLean.Falcon
