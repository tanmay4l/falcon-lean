/-
  The Falcon guard for lean-svm.

  Quantperp's Rust guard, instruction for instruction: the same account layout, digests, checks
  in the same order and error codes. The one piece of cryptography, Falcon-512 (verifying a signature, preparing a
  public key), is the Falcon verifier's (`verifier/`), called by CPI: a failed verification fails the
  transaction.

  Instructions (first data byte):
  * `0 Register`        accounts `payer, authority, system, staging, verifier`; data `realm, wire_key, bump`, then
                        the staging bump for a verifier that takes it (the Lean verifier)
  * `1 Execute`         accounts `authority, target, target accounts.., verifier`
  * `2 RegisterQuorum`  accounts `payer, authority, system, member0, member1, member2`; data `realm, fingerprints[3], bump`
  * `3 Stage` / `4 Approve`  as `Execute`, data prefixed with the member index
  * `5 ExecuteBatch`    accounts `authority, (target, its accounts..)*, verifier`

  Differences from the Rust guard, by necessity:
  * Registration takes the PDA bump in its data and does not check that it is the canonical one (lean-svm has no
    `create_program_address`). The runtime checks the seeds whenever the guard signs, so an account at another bump is
    still controlled only by its own Falcon key or keys.
  * The authority's address is not re-derived on each action: the account must be owned by the guard and laid out by
    its own registration, and the runtime refuses to sign for it unless its stored seeds derive its address.
  * Every guard instruction that verifies a signature carries the verifier program as its last account.
-/
import LeanSVM

open LeanSVM
open LeanSVM.CPI

namespace FalconGuardLean.Guard

/-! ### Layout and limits -/

def VERSION : UInt8 := 1
def QUORUM_VERSION : UInt8 := 2
def NONCE_OFFSET : UInt64 := 2
def REALM_OFFSET : UInt64 := 10
def KEY_HASH_OFFSET : UInt64 := 42
def PREPARED_OFFSET : UInt64 := 74
def PREPARED_LEN : UInt64 := 1024
def STATE_LEN : UInt64 := 1098
def APPROVALS_OFFSET : UInt64 := 74 + 3 * 1024
def APPROVAL_LEN : UInt64 := 41
def QUORUM_STATE_LEN : UInt64 := 74 + 3 * 1024 + 3 * 41
def SIG_LEN : UInt64 := 666
def PUBKEY_LEN : UInt64 := 897
/-- The verifier's staged key: `sha256(wire key) || payer || prepared`. -/
def STAGING_LEN : UInt64 := 1088
def MAX_ACCOUNTS : UInt64 := 32
def MAX_BATCH : UInt64 := 8
def MAX_INPUT : UInt64 := 72
def WRITABLE : UInt8 := 1
def SIGNER : UInt8 := 2
def PORTFOLIO_LEN : UInt64 := 976

/-- The Rust guard's error codes. `Custom(0)` is `customBase`: a plain 0 would be success. -/
def E_NONCE_MISMATCH : UInt64 := Err.customBase
def E_AUTHORIZATION_EXPIRED : UInt64 := Err.custom 1
def E_NONCE_EXHAUSTED : UInt64 := Err.custom 3
def E_QUORUM_REQUIRED : UInt64 := Err.custom 4
def E_APPROVAL_MISSING : UInt64 := Err.custom 5
def E_APPROVAL_STALE : UInt64 := Err.custom 6
def E_INVALID_ACCOUNT_OWNER : UInt64 := 0x0000001700000000

/-! ### Program keys -/

@[noinline] def keyIs (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a ← loadU64 p 0
  let b ← loadU64 p 8
  let c ← loadU64 p 16
  let d ← loadU64 p 24
  return a == w0 && b == w1 && c == w2 && d == w3

def isPercolator (p : Ptr) : SolanaM Bool := keyIs p 0x4eb8b5c7002ac566 0x0a46b83bb174b400 0x797ea5f2e77ad2c6 0x631150892a29e780
def isLimitMatcher (p : Ptr) : SolanaM Bool := keyIs p 0x70817ce2e71bffe3 0xd66fe60775ee58d3 0x8baf48058a4c20a1 0x81449f8faac7e388
def isAmmLp (p : Ptr) : SolanaM Bool := keyIs p 0xf031b47d129cd66b 0x5df23dd432ae1a77 0x050980fc14cbfddc 0xd43ff389b42b1332
def isToken (p : Ptr) : SolanaM Bool := keyIs p 0x93a165d7e1f6dd06 0xac79ebce46e1cbd9 0x91375b5fed85b41c 0xa900ff7e85f58c3a
def isToken2022 (p : Ptr) : SolanaM Bool := keyIs p 0xde8f75eee1f6dd06 0xdacd6ce4bc5d4218 0x270db9834dfc1ab6 0xfc8ba1d828f9bdfe
def isLoader (p : Ptr) : SolanaM Bool := keyIs p 0xb0a1884e91f6a802 0x2bae63f73e1510e2 0xd224c1163db9c200 0x00008004107a53c0
def isSystem (p : Ptr) : SolanaM Bool := keyIs p 0 0 0 0
/-- The Falcon verifier this guard trusts. -/
def isVerifier (p : Ptr) : SolanaM Bool := keyIs p 0x2e467fadd95ee850 0x0b97eb2cddfeae4d 0xf405ff6e2611f9b2 0x20691acf44396ae3

/-! ### Constant byte strings -/

def writeDomain (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 0x726570746e617571
  storeU64 p 8 0x6e6f636c61662f70
  storeU64 p 16 0x6c6f6674726f702d
  storeU64 p 24 0x75636578652f6f69
  storeU8 p 32 0x74
  storeU8 p 33 0x65
  storeU8 p 34 0x2f
  storeU8 p 35 0x76
  storeU8 p 36 0x31

def writeBatchDomain (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 0x726570746e617571
  storeU64 p 8 0x6e6f636c61662f70
  storeU64 p 16 0x6c6f6674726f702d
  storeU64 p 24 0x75636578652f6f69
  storeU64 p 32 0x68637461622d6574
  storeU8 p 40 0x2f
  storeU8 p 41 0x76
  storeU8 p 42 0x31

/-- The PDA seed of a single-key account (`falcon-portfolio`, 16 bytes) or a 2-of-3 one (`falcon-quorum`, 13). -/
def writeSeed (p : Ptr) (quorum : Bool) : SolanaM UInt64 := do
  if quorum then
    storeU64 p 0 0x712d6e6f636c6166
    storeU8 p 8 0x75
    storeU8 p 9 0x6f
    storeU8 p 10 0x72
    storeU8 p 11 0x75
    storeU8 p 12 0x6d
    return 13
  else
    storeU64 p 0 0x702d6e6f636c6166
    storeU64 p 8 0x6f696c6f6674726f
    return 16

/-- The four signer seeds `[seed, realm, key hash, bump]` at `seeds`, with the seed bytes at `seedBytes`. -/
def writeSeeds (seeds seedBytes realmPtr keyHashPtr bumpPtr : Ptr) (quorum : Bool) : SolanaM Unit := do
  let seedLen ← writeSeed seedBytes quorum
  storeU64 seeds 0 seedBytes
  storeU64 seeds 8 seedLen
  storeU64 seeds 16 realmPtr
  storeU64 seeds 24 32
  storeU64 seeds 32 keyHashPtr
  storeU64 seeds 40 32
  storeU64 seeds 48 bumpPtr
  storeU64 seeds 56 1

/-! ### Input -/

/-- Walk the `n` input accounts into `views` (8 bytes each); a duplicate entry resolves to the account it repeats. -/
def collectLoop (views cur i n : UInt64) : SolanaM UInt64 := do
  if h : i < n then
    let d ← rawLoadU8 cur
    if d == ABI.nonDupMarker then
      storeU64 views (i * 8) cur
    else
      SolanaM.require (d.toUInt64 < i) Err.invalidAccountData
      storeU64 views (i * 8) (← loadU64 views (d.toUInt64 * 8))
    collectLoop views (← AccountView.nextCursor cur) (i + 1) n
  else
    return cur
termination_by (n.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)]
  omega

/-- Account `i` of the input. -/
@[inline] def viewAt (views i : UInt64) : SolanaM AccountView := loadU64 views (i * 8)

/-! ### Rent -/

/-- `Rent::minimum_balance(len)` from the Rent sysvar, for the exemption thresholds the runtime uses (1.0 or 2.0). -/
@[noinline] def minimumBalance (len : UInt64) : SolanaM UInt64 := do
  let r ← stackAlloc 24
  SolanaM.require ((← sysGetRent r) == 0) Err.unsupportedSysvar
  let base ← checkedMul64 (len + 128) (← loadU64 r 0)
  let threshold ← loadU64 r 8
  if threshold == 0x3FF0000000000000 then return base
  else if threshold == 0x4000000000000000 then checkedAdd64 base base
  else SolanaM.fail Err.unsupportedSysvar

/-! ### Per-instruction rules (the Rust guard's `target_metas`) -/

/-- Position of the first account `0..count-1` (from `base`) whose key is the authority's, or `count`. -/
def authorityIndexLoop (views base authority i count : UInt64) : SolanaM UInt64 := do
  if h : i < count then
    if (← pubkeyEq (AccountView.keyPtr (← viewAt views (base + i))) (AccountView.keyPtr authority)) then return i
    authorityIndexLoop views base authority (i + 1) count
  else
    return count
termination_by (count.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

/-- No account `0..i-1` (from `base`) has the key at `key`. -/
def noEarlierLoop (views base key j i : UInt64) : SolanaM Bool := do
  if h : j < i then
    if (← pubkeyEq (AccountView.keyPtr (← viewAt views (base + j))) key) then return false
    noEarlierLoop views base key (j + 1) i
  else
    return true
termination_by (i.toNat - j.toNat)
decreasing_by
  have hlt : j.toNat < i.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (j + 1).toNat = j.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := i.toNat_lt; omega)]
  omega

/-- Only writable and signer flag bits, never the target itself, no repeated key, the authority flagged exactly as
    signer, and every other signer or writable flag backed by the transaction. -/
def metaChecksLoop (views base authority target flagsPtr i count : UInt64) : SolanaM Unit := do
  if h : i < count then
    let acc ← viewAt views (base + i)
    let flag ← loadU8 flagsPtr i
    SolanaM.require (flag &&& 0xFC == 0) Err.invalidArgument
    SolanaM.require (!(← pubkeyEq (AccountView.keyPtr acc) (AccountView.keyPtr target))) Err.invalidArgument
    SolanaM.require (← noEarlierLoop views base (AccountView.keyPtr acc) 0 i) Err.invalidArgument
    if (← pubkeyEq (AccountView.keyPtr acc) (AccountView.keyPtr authority)) then
      SolanaM.require (flag == SIGNER) Err.invalidArgument
    else if flag &&& SIGNER != 0 then
      SolanaM.require (← AccountView.isSigner acc) Err.missingRequiredSignature
    if flag &&& WRITABLE != 0 then
      SolanaM.require (← AccountView.isWritable acc) Err.invalidArgument
    metaChecksLoop views base authority target flagsPtr (i + 1) count
  else
    return ()
termination_by (count.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

/-- A percolator-lean Portfolio account (owner, size, magic) whose owner field is `authority`. -/
def portfolioOwnedBy (acc authority : AccountView) : SolanaM Bool := do
  if !(← isPercolator (AccountView.ownerPtr acc)) then return false
  if (← AccountView.dataLen acc) != PORTFOLIO_LEN then return false
  if (← AccountView.readDataU32 acc 0) != 0x4f4c4650 then return false
  pubkeyEq (AccountView.dataPtr acc + 56) (AccountView.keyPtr authority)

/-- Which instructions a Falcon account may authorize, by target program (the Rust guard's allowlist). -/
def allowed (views base authority target flagsPtr payloadPtr payloadLen count authIndex : UInt64) (progId : Ptr) :
    SolanaM Bool := do
  let tag ← loadU8 payloadPtr 0
  let tk := AccountView.keyPtr target
  let isSelf ← pubkeyEq tk progId
  let isTok ← isToken tk
  let isTok22 ← isToken2022 tk
  let isLdr ← isLoader tk
  let isSys ← isSystem tk
  let isLm ← isLimitMatcher tk
  if isSelf then
    -- The guard's own actions: replace the key (2), burn a nonce (3).
    if authIndex != 0 then return false
    let f0 ← loadU8 flagsPtr 0
    if tag == 2 then
      if payloadLen != 33 || count != 2 then return false
      let f1 ← loadU8 flagsPtr 1
      return f0 == SIGNER && f1 == 0
    else if tag == 3 then
      return payloadLen == 1 && count == 1 && f0 == SIGNER
    else return false
  else if isTok || isTok22 then
    -- TransferChecked [source, mint, destination, authority].
    return tag == 12 && payloadLen == 10 && count == 4 && authIndex == 3
  else if isLdr then
    -- Upgrade [programdata, program, buffer, spill, rent, clock, authority]; SetAuthority [account, current, (new)].
    if payloadLen != 4 then return false
    let b1 ← loadU8 payloadPtr 1
    let b2 ← loadU8 payloadPtr 2
    let b3 ← loadU8 payloadPtr 3
    if b1 != 0 || b2 != 0 || b3 != 0 then return false
    if tag == 3 then return count == 7 && authIndex == 6
    else if tag == 4 then return (count == 2 || count == 3) && authIndex == 1
    else return false
  else if isSys then
    -- Transfer [authority, destination] of the authority's own lamports.
    if payloadLen != 12 || count != 2 || authIndex != 0 then return false
    let op ← loadU32 payloadPtr 0
    let f0 ← loadU8 flagsPtr 0
    let f1 ← loadU8 flagsPtr 1
    return op == 2 && f0 == SIGNER && f1 == WRITABLE
  else if isLm then
    -- InitBook, PlaceOrder (a plain limit must carry PriceImprove), CancelOrder, CancelAll: the book owner at 1.
    if authIndex != 1 then return false
    if tag == 0 then return payloadLen == 1 && count == 4
    else if tag == 1 then
      if payloadLen != 54 || count != 2 then return false
      let orderType ← loadU8 payloadPtr 2
      let orderFlags ← loadU8 payloadPtr 4
      return orderType != 0 || orderFlags &&& 8 != 0
    else if tag == 3 then return payloadLen == 2 && count == 2
    else if tag == 4 then return payloadLen == 1 && count == 2
    else return false
  else
    -- percolator-lean, where the portfolio owner signs.
    if tag == 5 then return payloadLen == 1 && count == 3 && authIndex == 2
    else if tag == 6 then
      if !(payloadLen == 9 && count == 7 && authIndex == 2) then return false
      portfolioOwnedBy (← viewAt views (base + 1)) authority
    else if tag == 7 then return payloadLen == 9 && count >= 7 && count <= 15 && authIndex == 2
    else if tag == 19 then return payloadLen == 1 && count == 3 && authIndex == 1
    else if tag == 22 then return payloadLen == 1 && (count == 2 || count == 3) && authIndex == 1
    else if tag == 23 then
      if payloadLen < 2 then return false
      let legs := (← loadU8 payloadPtr 1).toUInt64
      if !(legs >= 1 && legs <= 8 && payloadLen == 2 + 18 * legs && count >= 6 + legs && authIndex == 2) then
        return false
      isAmmLp (AccountView.keyPtr (← viewAt views (base + 3)))
    else return false

/-- `target_metas` without building the metas: the allowlist, then the per-account checks. -/
def checkInstruction (views base authority target flagsPtr payloadPtr payloadLen count : UInt64) (progId : Ptr) :
    SolanaM Unit := do
  let authIndex ← authorityIndexLoop views base authority 0 count
  SolanaM.require (← allowed views base authority target flagsPtr payloadPtr payloadLen count authIndex progId)
    Err.invalidArgument
  metaChecksLoop views base authority target flagsPtr 0 count

/-- The Rust guard's `requires_quorum`: withdrawals, closing and matcher binding on percolator-lean, and everything
    outside percolator-lean and LimitMatcher. -/
def requiresQuorum (target payloadPtr : Ptr) : SolanaM Bool := do
  if (← isPercolator (AccountView.keyPtr target)) then
    let tag ← loadU8 payloadPtr 0
    return tag == 7 || tag == 19 || tag == 22
  else
    return !(← isLimitMatcher (AccountView.keyPtr target))

/-! ### Digests -/

/-- Hash entries for accounts `0..count-1` from `base`: each key, then its flag byte. -/
def digestAccountsLoop (vals views base flagsPtr i count : UInt64) : SolanaM Unit := do
  if h : i < count then
    let acc ← viewAt views (base + i)
    storeU64 vals (i * 32) (AccountView.keyPtr acc)
    storeU64 vals (i * 32 + 8) 32
    storeU64 vals (i * 32 + 16) (flagsPtr + i)
    storeU64 vals (i * 32 + 24) 1
    digestAccountsLoop vals views base flagsPtr (i + 1) count
  else
    return ()
termination_by (count.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

/-- The single-action digest: SHA-256 over the domain, guard, authority, nonce, expiry, target, account count, each
    account's key and flag, and the payload. -/
@[noinline] def digest (out progId authority target dataPtr flagsPtr payloadPtr payloadLen views count : UInt64) :
    SolanaM Unit := do
  let buf ← stackAlloc (48 + 16 * (8 + 2 * MAX_ACCOUNTS))
  let vals := buf + 48
  writeDomain buf
  storeU64 vals 0 buf
  storeU64 vals 8 37
  storeU64 vals 16 progId
  storeU64 vals 24 32
  storeU64 vals 32 (AccountView.keyPtr authority)
  storeU64 vals 40 32
  storeU64 vals 48 dataPtr
  storeU64 vals 56 8
  storeU64 vals 64 (dataPtr + 8)
  storeU64 vals 72 8
  storeU64 vals 80 (AccountView.keyPtr target)
  storeU64 vals 88 32
  storeU64 vals 96 (flagsPtr - 1)
  storeU64 vals 104 1
  digestAccountsLoop (vals + 112) views 2 flagsPtr 0 count
  let tail := vals + 112 + 32 * count
  storeU64 tail 0 payloadPtr
  storeU64 tail 8 payloadLen
  SolanaM.require ((← sha256 vals (8 + 2 * count) out) == 0) Err.invalidArgument

/-! ### Calls out -/

/-- Ask the verifier to check `signature` over `digestPtr` against the prepared key at `offset` in `keyAccount`. -/
@[noinline] def verifyCpi (verifier keyAccount offset digestPtr signaturePtr : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc (40 + 16 + 56 + 704)
  let metas := buf + 40
  let infos := buf + 56
  let vdata := buf + 112
  writeMeta metas keyAccount 0 0
  writeAccountInfo infos keyAccount
  storeU8 vdata 0 0
  storeU32 vdata 1 offset.toUInt32
  memcpy (vdata + 5) digestPtr 32
  memcpy (vdata + 37) signaturePtr SIG_LEN
  writeInstruction buf (AccountView.keyPtr verifier) metas 1 vdata (5 + 32 + SIG_LEN)
  let rc ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc

/-- Metas and account infos for accounts `0..count-1` from `base`. -/
def targetMetasLoop (metas infos views base flagsPtr i count : UInt64) : SolanaM Unit := do
  if h : i < count then
    let acc ← viewAt views (base + i)
    let flag ← loadU8 flagsPtr i
    writeMeta (metas + 16 * i) acc (if flag &&& WRITABLE != 0 then 1 else 0) (if flag &&& SIGNER != 0 then 1 else 0)
    writeAccountInfo (infos + 56 * i) acc
    targetMetasLoop metas infos views base flagsPtr (i + 1) count
  else
    return ()
termination_by (count.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

/-- Run an instruction with the authority as signer, using the seeds stored in its account. -/
@[noinline] def invokeTarget (target authority views base flagsPtr payloadPtr payloadLen count : UInt64) (quorum : Bool) :
    SolanaM Unit := do
  let buf ← stackAlloc (40 + 16 * MAX_ACCOUNTS + 56 * MAX_ACCOUNTS + 16 + 64 + 16)
  let metas := buf + 40
  let infos := metas + 16 * MAX_ACCOUNTS
  let seedBytes := infos + 56 * MAX_ACCOUNTS
  let seeds := seedBytes + 16
  let signers := seeds + 64
  let state := AccountView.dataPtr authority
  writeSeeds seeds seedBytes (state + REALM_OFFSET) (state + KEY_HASH_OFFSET) (state + 1) quorum
  storeU64 signers 0 seeds
  storeU64 signers 8 4
  targetMetasLoop metas infos views base flagsPtr 0 count
  writeInstruction buf (AccountView.keyPtr target) metas count payloadPtr payloadLen
  let rc ← sysInvokeSignedC buf infos count signers 1
  SolanaM.require (rc == 0) rc

/-- A System Program call on the authority: a transfer from `payer` (unsigned by the guard), or an instruction signed
    with the authority's seeds at `seedsPtr`. -/
@[noinline] def systemCpi (system payer authority dataPtr dataLen seedsPtr : UInt64) (transfer : Bool) : SolanaM Unit := do
  let buf ← stackAlloc (40 + 32 + 112 + 16)
  let metas := buf + 40
  let infos := buf + 72
  let signers := buf + 184
  if transfer then
    writeMeta metas payer 1 1
    writeAccountInfo infos payer
    writeMeta (metas + 16) authority 1 0
    writeAccountInfo (infos + 56) authority
    writeInstruction buf (AccountView.keyPtr system) metas 2 dataPtr dataLen
    let rc ← sysInvokeSignedC buf infos 2 0 0
    SolanaM.require (rc == 0) rc
  else
    writeMeta metas authority 1 1
    writeAccountInfo infos authority
    storeU64 signers 0 seedsPtr
    storeU64 signers 8 4
    writeInstruction buf (AccountView.keyPtr system) metas 1 dataPtr dataLen
    let rc ← sysInvokeSignedC buf infos 1 signers 1
    SolanaM.require (rc == 0) rc

/-- Fund (up to rent exemption), allocate and assign the new authority to the guard, signed with its seeds. -/
@[noinline] def allocateAuthority (system payer authority len seeds : UInt64) (progId : Ptr) : SolanaM Unit := do
  let ixData ← stackAlloc 40
  let minimum ← minimumBalance len
  let held ← AccountView.lamports authority
  if minimum > held then
    storeU32 ixData 0 2
    storeU64 ixData 4 (minimum - held)
    systemCpi system payer authority ixData 12 0 true
  storeU32 ixData 0 8
  storeU64 ixData 4 len
  systemCpi system payer authority ixData 12 seeds false
  storeU32 ixData 0 1
  memcpy (ixData + 4) progId 32
  systemCpi system payer authority ixData 36 seeds false

/-- The verifier's `StagePreparedKey` (data `1, wire key`, then the staging bump at `bumpPtr` when `withBump`: the Lean
    verifier takes it, the Rust one finds it) or, when `close`, `CloseStaged` (data `2`). -/
@[noinline] def verifierStaging (verifier payer staging system wireKey bumpPtr : UInt64) (withBump close : Bool) :
    SolanaM Unit := do
  let buf ← stackAlloc (40 + 48 + 168 + 904)
  let metas := buf + 40
  let infos := buf + 88
  let vdata := buf + 256
  if close then
    writeMeta metas staging 1 0
    writeAccountInfo infos staging
    writeMeta (metas + 16) payer 1 1
    writeAccountInfo (infos + 56) payer
    storeU8 vdata 0 2
    writeInstruction buf (AccountView.keyPtr verifier) metas 2 vdata 1
    let rc ← sysInvokeSignedC buf infos 2 0 0
    SolanaM.require (rc == 0) rc
  else
    writeMeta metas payer 1 1
    writeAccountInfo infos payer
    writeMeta (metas + 16) staging 1 0
    writeAccountInfo (infos + 56) staging
    writeMeta (metas + 32) system 0 0
    writeAccountInfo (infos + 112) system
    storeU8 vdata 0 1
    memcpy (vdata + 1) wireKey PUBKEY_LEN
    if withBump then
      storeU8 vdata (1 + PUBKEY_LEN) (← loadU8 bumpPtr 0)
    writeInstruction buf (AccountView.keyPtr verifier) metas 3 vdata (if withBump then 2 + PUBKEY_LEN else 1 + PUBKEY_LEN)
    let rc ← sysInvokeSignedC buf infos 3 0 0
    SolanaM.require (rc == 0) rc

/-- Move the authority's own lamports above its rent minimum to `dest` (the Rust guard's `transfer_sol`). -/
def transferSol (authority dest amount : UInt64) : SolanaM Unit := do
  let minimum ← minimumBalance (← AccountView.dataLen authority)
  let lamports ← AccountView.lamports authority
  let available := if lamports > minimum then lamports - minimum else 0
  SolanaM.require (amount <= available) Err.insufficientFunds
  let balance ← checkedAdd64 (← AccountView.lamports dest) amount
  AccountView.setLamports authority (lamports - amount)
  AccountView.setLamports dest balance

/-! ### Registration -/

/-- The Rust guard's `validate_registration`. -/
def validateRegistration (payer authority system : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require ((← AccountView.isWritable payer) && (← AccountView.isWritable authority)
    && !(← pubkeyEq (AccountView.keyPtr payer) (AccountView.keyPtr authority))) Err.invalidArgument
  SolanaM.require ((← isSystem (AccountView.keyPtr system)) && (← AccountView.isExecutable system)) Err.incorrectProgramId
  SolanaM.require (!(← pubkeyEq (AccountView.ownerPtr authority) progId)) Err.accountAlreadyInitialized
  SolanaM.require ((← isSystem (AccountView.ownerPtr payer)) && (← isSystem (AccountView.ownerPtr authority))
    && (← AccountView.dataLen authority) == 0) E_INVALID_ACCOUNT_OWNER

/-- `Register`: data `realm[32], wire_key[897], bump`. The verifier prepares the key into its staging account, the guard
    creates the authority PDA (seeds `falcon-portfolio, realm, sha256(wire_key), bump`), copies the prepared key in
    and has the verifier return the staging rent to the payer. -/
def register (views n : UInt64) (data : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 5) Err.invalidArgument
  let payer ← viewAt views 0
  let authority ← viewAt views 1
  let system ← viewAt views 2
  let staging ← viewAt views 3
  let verifier ← viewAt views 4
  -- `realm, wire_key, bump`, then, for the Lean verifier, the staging account's bump.
  SolanaM.require (data.len == 32 + PUBKEY_LEN + 1 || data.len == 32 + PUBKEY_LEN + 2) Err.invalidInstructionData
  let withBump := data.len == 32 + PUBKEY_LEN + 2
  validateRegistration payer authority system progId
  SolanaM.require ((← AccountView.isExecutable verifier) && (← isVerifier (AccountView.keyPtr verifier))) Err.incorrectProgramId
  let buf ← stackAlloc (16 + 32 + 16 + 64)
  let vals := buf
  let keyHash := buf + 16
  let seedBytes := buf + 48
  let seeds := buf + 64
  storeU64 vals 0 (data.ptr + 32)
  storeU64 vals 8 PUBKEY_LEN
  SolanaM.require ((← sha256 vals 1 keyHash) == 0) Err.invalidArgument
  verifierStaging verifier payer staging system (data.ptr + 32) (data.ptr + 32 + PUBKEY_LEN + 1) withBump false
  SolanaM.require ((← isVerifier (AccountView.ownerPtr staging)) && (← AccountView.dataLen staging) == STAGING_LEN
    && (← pubkeyEq (AccountView.dataPtr staging) keyHash)) Err.invalidAccountData
  writeSeeds seeds seedBytes data.ptr keyHash (data.ptr + 32 + PUBKEY_LEN) false
  allocateAuthority system payer authority STATE_LEN seeds progId
  let state := AccountView.dataPtr authority
  AccountView.writeDataU8 authority 0 VERSION
  AccountView.writeDataU8 authority 1 (← loadU8 data.ptr (32 + PUBKEY_LEN))
  AccountView.writeDataU64 authority NONCE_OFFSET 0
  memcpy (state + REALM_OFFSET) data.ptr 32
  memcpy (state + KEY_HASH_OFFSET) keyHash 32
  memcpy (state + PREPARED_OFFSET) (AccountView.dataPtr staging + 64) PREPARED_LEN
  -- Return the staging account's rent when this payer staged it; a key someone else staged first stays theirs to close.
  if (← pubkeyEq (AccountView.dataPtr staging + 32) (AccountView.keyPtr payer)) then
    verifierStaging verifier payer staging system 0 0 false true

/-- Check member `i` of a new 2-of-3 account and copy its prepared key into slot `i`. -/
def quorumMembersLoop (views authority fingerprints realmPtr tmp i : UInt64) (progId : Ptr) : SolanaM Unit := do
  if h : i < 3 then
    let member ← viewAt views (3 + i)
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr member) progId) E_INVALID_ACCOUNT_OWNER
    let isAuthority ← pubkeyEq (AccountView.keyPtr member) (AccountView.keyPtr authority)
    let w ← AccountView.isWritable member
    let sg ← AccountView.isSigner member
    SolanaM.require (!isAuthority && !w && !sg) Err.invalidArgument
    let len ← AccountView.dataLen member
    let version ← AccountView.readDataU8 member 0
    SolanaM.require ((len == STATE_LEN && version == VERSION) || (len == QUORUM_STATE_LEN && version == QUORUM_VERSION))
      Err.invalidAccountData
    let sameRealm ← pubkeyEq (AccountView.dataPtr member + REALM_OFFSET) realmPtr
    SolanaM.require (version == VERSION && sameRealm) Err.invalidAccountData
    storeU64 tmp 0 (AccountView.dataPtr member + PREPARED_OFFSET)
    storeU64 tmp 8 PREPARED_LEN
    SolanaM.require ((← sha256 tmp 1 (tmp + 16)) == 0) Err.invalidArgument
    SolanaM.require (← pubkeyEq (tmp + 16) (fingerprints + 32 * i)) Err.invalidAccountData
    memcpy (AccountView.dataPtr authority + PREPARED_OFFSET + PREPARED_LEN * i) (AccountView.dataPtr member + PREPARED_OFFSET)
      PREPARED_LEN
    quorumMembersLoop views authority fingerprints realmPtr tmp (i + 1) progId
  else
    return ()
termination_by (3 - i.toNat)
decreasing_by
  have hlt : i.toNat < 3 := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- `RegisterQuorum`: data `realm[32], fingerprints[3][32], bump`. The authority PDA is seeded with
    `falcon-quorum, realm, sha256(fingerprints), bump`; each member is a registered single-key account of the same realm
    whose prepared key hashes to its fingerprint. -/
def registerQuorum (views n : UInt64) (data : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (n == 6) Err.invalidArgument
  SolanaM.require (data.len == 32 * 4 + 1) Err.invalidInstructionData
  let payer ← viewAt views 0
  let authority ← viewAt views 1
  let system ← viewAt views 2
  validateRegistration payer authority system progId
  let fingerprints := data.ptr + 32
  SolanaM.require (!(← pubkeyEq fingerprints (fingerprints + 32)) && !(← pubkeyEq fingerprints (fingerprints + 64))
    && !(← pubkeyEq (fingerprints + 32) (fingerprints + 64))) Err.invalidArgument
  let buf ← stackAlloc (16 + 32 + 16 + 64)
  let fingerprintHash := buf + 16
  let seedBytes := buf + 48
  let seeds := buf + 64
  storeU64 buf 0 fingerprints
  storeU64 buf 8 96
  SolanaM.require ((← sha256 buf 1 fingerprintHash) == 0) Err.invalidArgument
  writeSeeds seeds seedBytes data.ptr fingerprintHash (data.ptr + 128) true
  allocateAuthority system payer authority QUORUM_STATE_LEN seeds progId
  let state := AccountView.dataPtr authority
  AccountView.writeDataU8 authority 0 QUORUM_VERSION
  AccountView.writeDataU8 authority 1 (← loadU8 data.ptr 128)
  AccountView.writeDataU64 authority NONCE_OFFSET 0
  memcpy (state + REALM_OFFSET) data.ptr 32
  memcpy (state + KEY_HASH_OFFSET) fingerprintHash 32
  let tmp ← stackAlloc 48
  quorumMembersLoop views authority fingerprints data.ptr tmp 0 progId

/-! ### Execute, Stage, Approve -/

/-- An approval of `digestPtr` by a member other than `member` (the Rust guard's `require_approval`). -/
def approvedBy (state member digestPtr i : UInt64) : SolanaM Bool := do
  if i == member then return false
  let slot := state + APPROVALS_OFFSET + APPROVAL_LEN * i
  if (← loadU8 slot 0) != 1 then return false
  pubkeyEq (slot + 9) digestPtr

def approvedByAnother (state member digestPtr : UInt64) : SolanaM Bool := do
  if (← approvedBy state member digestPtr 0) then return true
  if (← approvedBy state member digestPtr 1) then return true
  approvedBy state member digestPtr 2

/-- `Stage`: record `member`'s approval of the digest until `expiry` (the Rust guard's `quorum::stage`). -/
@[noinline] def stageApproval (authority member expiry hash : UInt64) : SolanaM Unit := do
  let slot := AccountView.dataPtr authority + APPROVALS_OFFSET + APPROVAL_LEN * member
  let used ← loadU8 slot 0
  let previous ← loadU64 slot 1
  SolanaM.require (!(used != 0 && expiry <= previous)) E_APPROVAL_STALE
  storeU8 slot 0 1
  storeU64 slot 1 expiry
  memcpy (slot + 9) hash 32

/-- Key replacement: copy in the prepared key of a registered, used single-key account of the same realm whose prepared
    key hashes to `expected`. -/
@[noinline] def replaceKey (authority candidate expected : UInt64) (progId : Ptr) : SolanaM Unit := do
  let state := AccountView.dataPtr authority
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr candidate) progId) E_INVALID_ACCOUNT_OWNER
  let clen ← AccountView.dataLen candidate
  let cversion ← AccountView.readDataU8 candidate 0
  SolanaM.require ((clen == STATE_LEN && cversion == VERSION) || (clen == QUORUM_STATE_LEN && cversion == QUORUM_VERSION))
    Err.invalidAccountData
  let cnonce ← AccountView.readDataU64 candidate NONCE_OFFSET
  let sameRealm ← pubkeyEq (AccountView.dataPtr candidate + REALM_OFFSET) (state + REALM_OFFSET)
  SolanaM.require (cnonce != 0 && cversion == VERSION && sameRealm) Err.invalidArgument
  let tmp ← stackAlloc 48
  storeU64 tmp 0 (AccountView.dataPtr candidate + PREPARED_OFFSET)
  storeU64 tmp 8 PREPARED_LEN
  SolanaM.require ((← sha256 tmp 1 (tmp + 16)) == 0) Err.invalidArgument
  SolanaM.require (← pubkeyEq (tmp + 16) expected) Err.invalidArgument
  memcpy (state + PREPARED_OFFSET) (AccountView.dataPtr candidate + PREPARED_OFFSET) PREPARED_LEN

/-- After a verified `Execute` or `Approve`: require another member's approval for `Approve`, apply a key replacement,
    advance the nonce, clear 2-of-3 approvals, then run the action (nothing more for the guard's own actions, a lamport
    move for a System transfer, otherwise the instruction signed with the authority's seeds). -/
@[noinline] def finishAction (views authority target flagsPtr payloadPtr payloadLen count nonce hash member
    stageOrApprove : UInt64) (progId : Ptr) (isQuorum isLocal isSys : Bool) : SolanaM Unit := do
  let state := AccountView.dataPtr authority
  if stageOrApprove == 2 then
    SolanaM.require (← approvedByAnother state member hash) E_APPROVAL_MISSING
  SolanaM.require (nonce != 0xFFFFFFFFFFFFFFFF) E_NONCE_EXHAUSTED
  let op0 ← loadU8 payloadPtr 0
  if isLocal && op0 == 2 then
    replaceKey authority (← viewAt views 3) (payloadPtr + 1) progId
  AccountView.writeDataU64 authority NONCE_OFFSET (nonce + 1)
  if isQuorum then
    memset (state + APPROVALS_OFFSET) 0 (3 * APPROVAL_LEN)
  if isLocal then
    pure ()
  else if isSys then
    transferSol authority (← viewAt views 3) (← loadU64 payloadPtr 4)
  else
    invokeTarget target authority views 2 flagsPtr payloadPtr payloadLen count isQuorum

/-- `Execute` (`stageOrApprove = 0`), `Stage` (1) or `Approve` (2) of one instruction, signed by `member`. -/
def executeOne (views n : UInt64) (data : LeanSVM.ByteSlice) (progId : Ptr) (stageOrApprove member : UInt64) :
    SolanaM Unit := do
  -- All scratch memory first: lean-svm sizes stack slots before any branch.
  let scratch ← stackAlloc 72
  let clock := scratch
  let hash := scratch + 40
  SolanaM.require (n >= 3) Err.notEnoughAccountKeys
  let authority ← viewAt views 0
  let target ← viewAt views 1
  let verifier ← viewAt views (n - 1)
  let count := n - 3
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr authority) progId) E_INVALID_ACCOUNT_OWNER
  SolanaM.require ((← AccountView.isWritable authority) && !(← AccountView.isWritable target)
    && !(← AccountView.isSigner target)) Err.invalidArgument
  let tk := AccountView.keyPtr target
  let isLocal ← pubkeyEq tk progId
  let isPerc ← isPercolator tk
  let isLm ← isLimitMatcher tk
  let isTok ← isToken tk
  let isTok22 ← isToken2022 tk
  let isSys ← isSystem tk
  let isLdr ← isLoader tk
  let known := isLocal || isPerc || isLm || isTok || isTok22 || isSys || isLdr
  SolanaM.require ((← AccountView.isExecutable target) && known) Err.incorrectProgramId
  SolanaM.require ((← AccountView.isExecutable verifier) && (← isVerifier (AccountView.keyPtr verifier))) Err.incorrectProgramId
  let countOff : UInt64 := 16 + SIG_LEN
  SolanaM.require (count >= 1 && count <= MAX_ACCOUNTS && data.len > countOff + 1 + count) Err.invalidInstructionData
  SolanaM.require ((← loadU8 data.ptr countOff).toUInt64 == count) Err.invalidInstructionData
  let flagsPtr := data.ptr + countOff + 1
  let payloadPtr := flagsPtr + count
  let payloadLen := data.len - (countOff + 1 + count)
  let len ← AccountView.dataLen authority
  let version ← AccountView.readDataU8 authority 0
  SolanaM.require ((len == STATE_LEN && version == VERSION) || (len == QUORUM_STATE_LEN && version == QUORUM_VERSION))
    Err.invalidAccountData
  let nonce ← loadU64 data.ptr 0
  let expiry ← loadU64 data.ptr 8
  SolanaM.require (nonce == (← AccountView.readDataU64 authority NONCE_OFFSET)) E_NONCE_MISMATCH
  SolanaM.require ((← getClock clock) == 0) Err.unsupportedSysvar
  SolanaM.require ((← loadU64 clock 0) <= expiry) E_AUTHORIZATION_EXPIRED
  let isQuorum := version == QUORUM_VERSION
  SolanaM.require (!isLdr || isQuorum) E_QUORUM_REQUIRED
  let isProtected ← requiresQuorum target payloadPtr
  -- The Rust guard's (is_quorum, quorum_action, local, protected) table.
  SolanaM.require (!(isQuorum && isLocal) && !(!isQuorum && stageOrApprove != 0)
    && !(isQuorum && stageOrApprove != 0 && !isProtected)) Err.invalidArgument
  SolanaM.require (!(isQuorum && stageOrApprove == 0 && !isLocal && isProtected)) E_QUORUM_REQUIRED
  checkInstruction views 2 authority target flagsPtr payloadPtr payloadLen count progId
  digest hash progId authority target data.ptr flagsPtr payloadPtr payloadLen views count
  verifyCpi verifier authority (PREPARED_OFFSET + PREPARED_LEN * member) hash (data.ptr + 16)
  if stageOrApprove == 1 then
    stageApproval authority member expiry hash
  else
    finishAction views authority target flagsPtr payloadPtr payloadLen count nonce hash member stageOrApprove progId
      isQuorum isLocal isSys

/-! ### Batch -/

/-- Decode items `i..k-1`, 48 bytes each at `items`: views index of its target, account count, flags, payload, payload
    length and the address of its account-count byte. Returns the data cursor and next views index after them. -/
def decodeBatchLoop (items dataPtr dataLen cursor next i k n : UInt64) : SolanaM (UInt64 × UInt64) := do
  if h : i < k then
    SolanaM.require (cursor < dataLen) Err.invalidInstructionData
    let count := (← loadU8 dataPtr cursor).toUInt64
    SolanaM.require (count >= 1 && count <= MAX_ACCOUNTS && next + 1 + count <= n && cursor + 1 + count + 2 <= dataLen)
      Err.invalidInstructionData
    let flagsAt := cursor + 1
    let len := (← loadU16 dataPtr (flagsAt + count)).toUInt64
    let payloadAt := flagsAt + count + 2
    SolanaM.require (len >= 1 && payloadAt + len <= dataLen) Err.invalidInstructionData
    let item := items + 48 * i
    storeU64 item 0 next
    storeU64 item 8 count
    storeU64 item 16 (dataPtr + flagsAt)
    storeU64 item 24 (dataPtr + payloadAt)
    storeU64 item 32 len
    storeU64 item 40 (dataPtr + cursor)
    decodeBatchLoop items dataPtr dataLen (payloadAt + len) (next + 1 + count) (i + 1) k n
  else
    return (cursor, next)
termination_by (k.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := k.toNat_lt; omega)]
  omega

/-- Each item's target must be an executable, read-only, unsigned percolator-lean or LimitMatcher program, and the
    instruction must pass the same rules as `Execute`. -/
def checkBatchLoop (items views authority i k : UInt64) (progId : Ptr) : SolanaM Unit := do
  if h : i < k then
    let item := items + 48 * i
    let targetIx ← loadU64 item 0
    let target ← viewAt views targetIx
    let tk := AccountView.keyPtr target
    let isPerc ← isPercolator tk
    let isLm ← isLimitMatcher tk
    SolanaM.require ((← AccountView.isExecutable target) && !(← AccountView.isWritable target)
      && !(← AccountView.isSigner target) && (isPerc || isLm)) Err.incorrectProgramId
    checkInstruction views (targetIx + 1) authority target (← loadU64 item 16) (← loadU64 item 24) (← loadU64 item 32)
      (← loadU64 item 8) progId
    checkBatchLoop items views authority (i + 1) k progId
  else
    return ()
termination_by (k.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := k.toNat_lt; omega)]
  omega

/-- Hash entries for items `i..k-1`: target key, account count byte, each account's key and flag, length, payload.
    Returns the number of entries written. -/
def batchDigestLoop (vals items views i k acc : UInt64) : SolanaM UInt64 := do
  if h : i < k then
    let item := items + 48 * i
    let targetIx ← loadU64 item 0
    let count ← loadU64 item 8
    let flagsPtr ← loadU64 item 16
    storeU64 vals 0 (AccountView.keyPtr (← viewAt views targetIx))
    storeU64 vals 8 32
    storeU64 vals 16 (← loadU64 item 40)
    storeU64 vals 24 1
    digestAccountsLoop (vals + 32) views (targetIx + 1) flagsPtr 0 count
    let tail := vals + 32 + 32 * count
    storeU64 tail 0 (flagsPtr + count)
    storeU64 tail 8 2
    storeU64 tail 16 (← loadU64 item 24)
    storeU64 tail 24 (← loadU64 item 32)
    batchDigestLoop (tail + 32) items views (i + 1) k (acc + 4 + 2 * count)
  else
    return acc
termination_by (k.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := k.toNat_lt; omega)]
  omega

/-- The batch digest: SHA-256 over the batch domain, guard, authority, nonce, expiry, instruction count, then per
    instruction its target, account count, accounts with flags, data length (u16) and data. -/
@[noinline] def batchDigest (out progId authority dataPtr items views k : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc (48 + 16 * (6 + 4 * MAX_BATCH + 2 * MAX_INPUT))
  let vals := buf + 48
  writeBatchDomain buf
  storeU64 vals 0 buf
  storeU64 vals 8 43
  storeU64 vals 16 progId
  storeU64 vals 24 32
  storeU64 vals 32 (AccountView.keyPtr authority)
  storeU64 vals 40 32
  storeU64 vals 48 dataPtr
  storeU64 vals 56 8
  storeU64 vals 64 (dataPtr + 8)
  storeU64 vals 72 8
  storeU64 vals 80 (dataPtr + 16 + SIG_LEN)
  storeU64 vals 88 1
  let used ← batchDigestLoop (vals + 96) items views 0 k 0
  SolanaM.require ((← sha256 vals (6 + used) out) == 0) Err.invalidArgument

/-- Run every item with the authority as signer. -/
def invokeBatchLoop (items views authority i k : UInt64) : SolanaM Unit := do
  if h : i < k then
    let item := items + 48 * i
    let targetIx ← loadU64 item 0
    invokeTarget (← viewAt views targetIx) authority views (targetIx + 1) (← loadU64 item 16) (← loadU64 item 24)
      (← loadU64 item 32) (← loadU64 item 8) false
    invokeBatchLoop items views authority (i + 1) k
  else
    return ()
termination_by (k.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := k.toNat_lt; omega)]
  omega

/-- `ExecuteBatch`: up to `MAX_BATCH` percolator-lean and LimitMatcher instructions of a single-key account under one
    signature. Data `nonce, expiry, signature, k`, then per instruction `count, flags[count], len:u16, payload[len]`. -/
def executeBatch (views n : UInt64) (data : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  let scratch ← stackAlloc (72 + 48 * MAX_BATCH)
  let clock := scratch
  let hash := scratch + 40
  let items := scratch + 72
  SolanaM.require (n >= 2) Err.notEnoughAccountKeys
  let authority ← viewAt views 0
  let verifier ← viewAt views (n - 1)
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr authority) progId) E_INVALID_ACCOUNT_OWNER
  SolanaM.require (← AccountView.isWritable authority) Err.invalidArgument
  let countOff : UInt64 := 16 + SIG_LEN
  SolanaM.require (data.len > countOff) Err.invalidInstructionData
  let k := (← loadU8 data.ptr countOff).toUInt64
  SolanaM.require (k >= 1 && k <= MAX_BATCH) Err.invalidInstructionData
  let (cursor, next) ← decodeBatchLoop items data.ptr data.len (countOff + 1) 1 0 k (n - 1)
  SolanaM.require (cursor == data.len && next == n - 1) Err.invalidInstructionData
  SolanaM.require ((← AccountView.isExecutable verifier) && (← isVerifier (AccountView.keyPtr verifier))) Err.incorrectProgramId
  let len ← AccountView.dataLen authority
  let version ← AccountView.readDataU8 authority 0
  SolanaM.require ((len == STATE_LEN && version == VERSION) || (len == QUORUM_STATE_LEN && version == QUORUM_VERSION))
    Err.invalidAccountData
  let nonce ← loadU64 data.ptr 0
  let expiry ← loadU64 data.ptr 8
  SolanaM.require (nonce == (← AccountView.readDataU64 authority NONCE_OFFSET)) E_NONCE_MISMATCH
  SolanaM.require ((← getClock clock) == 0) Err.unsupportedSysvar
  SolanaM.require ((← loadU64 clock 0) <= expiry) E_AUTHORIZATION_EXPIRED
  SolanaM.require (version == VERSION) E_QUORUM_REQUIRED
  checkBatchLoop items views authority 0 k progId
  batchDigest hash progId authority data.ptr items views k
  verifyCpi verifier authority PREPARED_OFFSET hash (data.ptr + 16)
  SolanaM.require (nonce != 0xFFFFFFFFFFFFFFFF) E_NONCE_EXHAUSTED
  AccountView.writeDataU64 authority NONCE_OFFSET (nonce + 1)
  invokeBatchLoop items views authority 0 k

/-! ### Entrypoint -/

def entrypoint (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n <= MAX_INPUT) Err.invalidArgument
  let views ← stackAlloc (8 * MAX_INPUT)
  let after ← collectLoop views (Input.firstAccount input) 0 n
  let data ← Input.instructionDataAt after
  let progId ← Input.programIdAt after
  SolanaM.require (data.len >= 1) Err.invalidInstructionData
  let tag ← loadU8 data.ptr 0
  let body : LeanSVM.ByteSlice := { ptr := data.ptr + 1, len := data.len - 1 }
  if tag == 0 then register views n body progId
  else if tag == 1 then executeOne views n body progId 0 0
  else if tag == 2 then registerQuorum views n body progId
  else if tag == 3 || tag == 4 then
    SolanaM.require (body.len >= 1) Err.invalidInstructionData
    let member := (← loadU8 body.ptr 0).toUInt64
    SolanaM.require (member < 3) Err.invalidInstructionData
    executeOne views n { ptr := body.ptr + 1, len := body.len - 1 } progId (if tag == 3 then 1 else 2) member
  else if tag == 5 then executeBatch views n body progId
  else SolanaM.fail Err.invalidInstructionData

end FalconGuardLean.Guard
