/-
  The Falcon-512 verifier program in Lean, with the interface of the Rust verifier in `reference/falcon-verifier`:

  - `0 Verify`: accounts `[key account]`, data `offset:u32, digest:[u8;32], signature:[u8;666]`. Fails with Custom(2)
    when the signature does not verify against the 1,024-byte prepared key at `offset` in the key account.
  - `1 StagePreparedKey`: accounts `[payer, staging, system]`, data `wire_key:[u8;897], bump:u8`. Prepares the key and
    writes `sha256(wire_key) || payer || prepared` into `staging`, this program's PDA `["prepared", sha256(wire_key),
    bump]`. lean-svm cannot derive a PDA, so the bump comes in the data (the Rust verifier finds it); the runtime checks
    the seeds when this program signs for a new staging account. A key already staged is left as it is (it must hold
    this key's hash), so its recorded payer, who paid its rent, stays the one who can close it.
  - `2 CloseStaged`: accounts `[staging, payer]`. Returns a staged key's rent to the payer who staged it, who signs.
-/
import FalconVerifierLean.Falcon

open LeanSVM
open FalconVerifierLean.Falcon

namespace FalconVerifierLean.Program

def STAGING_LEN : UInt64 := 1088
/-- "prepared", little-endian. -/
def PREPARED_SEED : UInt64 := 0x6465726170657270

def isSystem (p : Ptr) : SolanaM Bool := do
  return (← loadU64 p 0) == 0 && (← loadU64 p 8) == 0 && (← loadU64 p 16) == 0 && (← loadU64 p 24) == 0

/-- `Rent::minimum_balance(len)` from the Rent sysvar (exemption threshold 1.0 or 2.0), as the guard computes it. -/
@[noinline] def minimumBalance (len : UInt64) : SolanaM UInt64 := do
  let r ← stackAlloc 24
  SolanaM.require ((← sysGetRent r) == 0) Err.unsupportedSysvar
  let base ← checkedMul64 (len + 128) (← loadU64 r 0)
  let threshold ← loadU64 r 8
  if threshold == 0x3FF0000000000000 then return base
  else if threshold == 0x4000000000000000 then checkedAdd64 base base
  else SolanaM.fail Err.unsupportedSysvar

/-- A System Program instruction on `staging` alone (allocate when `allocate`, else assign to this program), signed
    with the seeds `["prepared", keyHash, bump]`. -/
@[noinline] def stagingCpi (system staging : AccountView) (keyHash : Ptr) (bump : UInt8) (progId : Ptr)
    (allocate : Bool) : SolanaM Unit := do
  -- 40 instruction + 16 meta + 56 info + 40 data + 16 seed bytes + 48 seeds + 16 signer = 232 bytes
  let buf ← stackAlloc 232
  let metas := buf + 40
  let infos := buf + 56
  let data := buf + 112
  let seedBytes := buf + 152
  let seeds := buf + 168
  let signer := buf + 216
  if allocate then
    storeU32 data 0 8
    storeU64 data 4 STAGING_LEN
  else
    storeU32 data 0 1
    pubkeyCopy (data + 4) progId
  storeU64 seedBytes 0 PREPARED_SEED
  storeU8 seedBytes 8 bump
  storeU64 seeds 0 seedBytes
  storeU64 seeds 8 8
  storeU64 seeds 16 keyHash
  storeU64 seeds 24 32
  storeU64 seeds 32 (seedBytes + 8)
  storeU64 seeds 40 1
  storeU64 signer 0 seeds
  storeU64 signer 8 3
  LeanSVM.CPI.writeMeta metas staging 1 1
  LeanSVM.CPI.writeAccountInfo infos staging
  LeanSVM.CPI.writeInstruction buf (AccountView.keyPtr system) metas 1 data (if allocate then 12 else 36)
  let rc ← sysInvokeSignedC buf infos 1 signer 1
  SolanaM.require (rc == 0) rc

def verifyIx (n : UInt64) (key : AccountView) (ix : LeanSVM.ByteSlice) : SolanaM Unit := do
  SolanaM.require (n == 1) Err.notEnoughAccountKeys
  SolanaM.require (ix.len == 1 + 4 + 32 + 666) Err.invalidInstructionData
  let offset := (← loadU32 ix.ptr 1).toUInt64
  let dataLen ← AccountView.dataLen key
  SolanaM.require (offset + 1024 <= dataLen) Err.invalidAccountData
  let prepared := AccountView.dataPtr key + offset
  SolanaM.require (prepared % 2 == 0) Err.invalidAccountData
  keyCheckLoop prepared 0 512
  verify prepared (ix.ptr + 37) (ix.ptr + 5)

def stageIx (n : UInt64) (payer : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  let keyHash ← stackAlloc 48
  SolanaM.require (n == 3) Err.notEnoughAccountKeys
  let staging ← AccountView.nextCursor payer
  let system ← AccountView.nextCursor staging
  AccountView.requireNonDup staging
  AccountView.requireNonDup system
  SolanaM.require (ix.len == 1 + 897 + 1 && (← AccountView.isSigner payer)
    && (← isSystem (AccountView.keyPtr system))) Err.invalidArgument
  let wire := ix.ptr + 1
  let bump ← loadU8 ix.ptr 898
  storeU64 keyHash 32 wire
  storeU64 keyHash 40 897
  SolanaM.require ((← sha256 (keyHash + 32) 1 keyHash) == 0) Err.invalidArgument
  -- A key already staged stays as it is: its contents are deterministic, and its payer, who alone can close it, is
  -- whoever paid its rent. A new staging account is checked by the runtime against the seeds when this program signs.
  if (← pubkeyEq (AccountView.ownerPtr staging) progId) then
    SolanaM.require ((← AccountView.dataLen staging) == STAGING_LEN
      && (← pubkeyEq (AccountView.dataPtr staging) keyHash)) Err.invalidSeeds
  else
    prepareKey wire (HEAP + 5120)
    let need ← minimumBalance STAGING_LEN
    let have_ ← AccountView.lamports staging
    if need > have_ then
      LeanSVM.CPI.systemTransfer system payer staging (need - have_)
    stagingCpi system staging keyHash bump progId true
    stagingCpi system staging keyHash bump progId false
    let out := AccountView.dataPtr staging
    memcpy out keyHash 32
    pubkeyCopy (out + 32) (AccountView.keyPtr payer)
    memcpy (out + 64) (HEAP + 5120) 1024

def closeIx (n : UInt64) (staging : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (ix.len == 1) Err.invalidInstructionData
  SolanaM.require (n == 2) Err.notEnoughAccountKeys
  let payer ← AccountView.nextCursor staging
  AccountView.requireNonDup payer
  SolanaM.require ((← pubkeyEq (AccountView.ownerPtr staging) progId) && (← AccountView.isWritable staging)
    && (← AccountView.isWritable payer)) Err.invalidArgument
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  SolanaM.require ((← AccountView.dataLen staging) == STAGING_LEN
    && (← pubkeyEq (AccountView.dataPtr staging + 32) (AccountView.keyPtr payer))) Err.invalidAccountData
  memset (AccountView.dataPtr staging) 0 STAGING_LEN
  let total ← checkedAdd64 (← AccountView.lamports payer) (← AccountView.lamports staging)
  AccountView.setLamports payer total
  AccountView.setLamports staging 0

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, first, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let tag ← loadU8 ix.ptr 0
  if tag == 0 then verifyIx n first ix
  else if tag == 1 then stageIx n first ix progId
  else if tag == 2 then closeIx n first ix progId
  else SolanaM.fail Err.invalidInstructionData

end FalconVerifierLean.Program
