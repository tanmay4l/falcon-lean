//! Falcon-512 for the Lean guard: the only cryptography the guard needs, and nothing else. The guard calls this
//! program by CPI; a failed verification fails the whole transaction.
//!
//! - `0 Verify`: accounts `[key account]`, data `offset:u32, digest:[u8;32], signature:[u8;666]`. Verifies against the
//!   1,024-byte prepared key at `offset` in the key account.
//! - `1 StagePreparedKey`: accounts `[payer, staging, system]`, data `wire_key:[u8;897]`. Prepares the key and writes
//!   `sha256(wire_key) || payer || prepared` into `staging`, this program's PDA `["prepared", sha256(wire_key)]`. A key
//!   already staged is left as it is, so its payer stays the one who can close it.
//! - `2 CloseStaged`: accounts `[staging, payer]`. Returns a staged key's rent to the payer who staged it, who signs.
//!   The guard copies a staged key into a new account and closes it in the same transaction.
use solana_falcon512::{
    Falcon512PreparedPubkey, Falcon512Pubkey, Falcon512Signature, FALCON_512_PREPARED_PUBKEY_LEN,
    FALCON_512_PUBKEY_LEN, FALCON_512_SIGNATURE_LEN,
};
use solana_program::{
    account_info::AccountInfo, entrypoint::ProgramResult, hash::hash, program::invoke_signed,
    program_error::ProgramError, pubkey::Pubkey, rent::Rent, system_instruction, system_program,
    sysvar::Sysvar,
};

pub const INVALID_SIGNATURE: u32 = 2;
pub const STAGING_SEED: &[u8] = b"prepared";
/// `sha256(wire_key)`, the payer, then the prepared key.
pub const STAGING_LEN: usize = 32 + 32 + FALCON_512_PREPARED_PUBKEY_LEN;
const VERIFY_LEN: usize = 4 + 32 + FALCON_512_SIGNATURE_LEN;

#[cfg(not(feature = "no-entrypoint"))]
solana_program::entrypoint!(process_instruction);

pub fn process_instruction(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    match data.split_first() {
        Some((0, data)) => verify(accounts, data),
        Some((1, data)) => stage_prepared_key(program_id, accounts, data),
        Some((2, [])) => close_staged(program_id, accounts),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

fn verify(accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let [key_account] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if data.len() != VERIFY_LEN {
        return Err(ProgramError::InvalidInstructionData);
    }
    let offset = u32::from_le_bytes(data[..4].try_into().unwrap()) as usize;
    let (digest, signature) = data[4..].split_at(32);
    let state = key_account.try_borrow_data()?;
    let prepared = state
        .get(offset..offset + FALCON_512_PREPARED_PUBKEY_LEN)
        .ok_or(ProgramError::InvalidAccountData)?;
    let prepared = Falcon512PreparedPubkey::<false>::try_from_slice(prepared).map_err(|_| ProgramError::InvalidAccountData)?;
    let signature = Falcon512Signature::try_from_slice(signature).map_err(|_| ProgramError::InvalidInstructionData)?;
    if signature.verify_with_prepared(digest, prepared) {
        Ok(())
    } else {
        Err(ProgramError::Custom(INVALID_SIGNATURE))
    }
}

fn stage_prepared_key(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let [payer, staging, system] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if data.len() != FALCON_512_PUBKEY_LEN || !payer.is_signer || system.key != &system_program::ID {
        return Err(ProgramError::InvalidArgument);
    }
    let key_hash = hash(data).to_bytes();
    let (address, bump) = Pubkey::find_program_address(&[STAGING_SEED, &key_hash], program_id);
    if staging.key != &address {
        return Err(ProgramError::InvalidSeeds);
    }
    // A key already staged stays as it is: its contents are deterministic, and its payer, who alone can close it, is
    // whoever paid its rent.
    if staging.owner == program_id {
        let out = staging.try_borrow_data()?;
        if out.len() != STAGING_LEN || out[..32] != key_hash {
            return Err(ProgramError::InvalidSeeds);
        }
        return Ok(());
    }
    let wire = Falcon512Pubkey::<false>::try_from_slice(data).map_err(|_| ProgramError::InvalidInstructionData)?;
    let prepared = wire.try_prepare_pubkey().map_err(|_| ProgramError::InvalidInstructionData)?;
    {
        let lamports = Rent::get()?.minimum_balance(STAGING_LEN).saturating_sub(staging.lamports());
        let seeds: &[&[u8]] = &[STAGING_SEED, &key_hash, &[bump]];
        if lamports > 0 {
            solana_program::program::invoke(
                &system_instruction::transfer(payer.key, staging.key, lamports),
                &[payer.clone(), staging.clone(), system.clone()],
            )?;
        }
        invoke_signed(&system_instruction::allocate(staging.key, STAGING_LEN as u64), &[staging.clone(), system.clone()], &[seeds])?;
        invoke_signed(&system_instruction::assign(staging.key, program_id), &[staging.clone(), system.clone()], &[seeds])?;
    }
    let mut out = staging.try_borrow_mut_data()?;
    out[..32].copy_from_slice(&key_hash);
    out[32..64].copy_from_slice(payer.key.as_ref());
    out[64..].copy_from_slice(prepared.as_bytes());
    Ok(())
}

fn close_staged(program_id: &Pubkey, accounts: &[AccountInfo]) -> ProgramResult {
    let [staging, payer] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if staging.owner != program_id || !staging.is_writable || !payer.is_writable {
        return Err(ProgramError::InvalidArgument);
    }
    if !payer.is_signer {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let mut data = staging.try_borrow_mut_data()?;
    if data.len() != STAGING_LEN || data[32..64] != payer.key.to_bytes() {
        return Err(ProgramError::InvalidAccountData);
    }
    data.fill(0);
    let lamports = payer.lamports().checked_add(staging.lamports()).ok_or(ProgramError::ArithmeticOverflow)?;
    **payer.try_borrow_mut_lamports()? = lamports;
    **staging.try_borrow_mut_lamports()? = 0;
    Ok(())
}
