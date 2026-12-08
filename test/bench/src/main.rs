// Local compute and outcome bench for a verifier build, on LiteSVM (no network): stage each fixture key, then run every
// verify case, printing one line per stage (hash of the prepared key) and per case (outcome and compute units), and the
// averages for valid signatures on stderr. Two builds behave the same if their stdout matches with the units removed.
//
//   cargo run --release -- <verifier.so> <fixtures.json>     (NOASSERT=1 to allow valid signatures to fail, for profiling)
use {
    litesvm::LiteSVM,
    sha2::{Digest, Sha256},
    solana_address::{address, Address},
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
};

const SYSTEM: Address = address!("11111111111111111111111111111111");
const BUDGET: Address = address!("ComputeBudget111111111111111111111111111111");

fn send(svm: &mut LiteSVM, payer: &Keypair, ix: Instruction) -> (String, u64) {
    svm.expire_blockhash();
    let limit = Instruction { program_id: BUDGET, accounts: vec![], data: [vec![2u8], 1_400_000u32.to_le_bytes().to_vec()].concat() };
    let msg = Message::new(&[limit, ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[payer], msg, svm.latest_blockhash());
    match svm.send_transaction(tx) {
        Ok(m) => ("ok".into(), m.compute_units_consumed),
        Err(e) => (format!("{:?}", e.err), e.meta.compute_units_consumed),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let so = std::fs::read(&args[1]).expect("program .so");
    let fx: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(&args[2]).expect("fixtures")).unwrap();
    let program = Address::new_unique();
    let mut svm = LiteSVM::new();
    svm.add_program(program, &so).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
    let (mut valid, mut stage_cu) = (vec![], vec![]);
    for (k, key) in fx["keys"].as_array().unwrap().iter().enumerate() {
        let pk = hex::decode(key["pk"].as_str().unwrap()).unwrap();
        let hash = Sha256::digest(&pk);
        let (staging, bump) = Address::find_program_address(&[b"prepared", &hash], &program);
        let stage = Instruction { program_id: program, data: [vec![1u8], pk.clone(), vec![bump]].concat(), accounts: vec![
            AccountMeta::new(payer.pubkey(), true), AccountMeta::new(staging, false), AccountMeta::new_readonly(SYSTEM, false)] };
        let (r, cu) = send(&mut svm, &payer, stage);
        assert_eq!(r, "ok", "stage key {k}");
        stage_cu.push(cu);
        let acct = svm.get_account(&staging).unwrap();
        println!("stage {k} {} {}", hex::encode(Sha256::digest(&acct.data[64..])), acct.data.len());
        for (c, case) in key["cases"].as_array().unwrap().iter().enumerate() {
            let data = [vec![0u8], 64u32.to_le_bytes().to_vec(), hex::decode(case["msg"].as_str().unwrap()).unwrap(),
                hex::decode(case["sig"].as_str().unwrap()).unwrap()].concat();
            let (r, cu) = send(&mut svm, &payer, Instruction { program_id: program, data, accounts: vec![AccountMeta::new_readonly(staging, false)] });
            let kind = case["kind"].as_str().unwrap();
            if kind == "valid" { if std::env::var("NOASSERT").is_err() { assert_eq!(r, "ok", "valid signature refused: key {k} case {c}"); } valid.push(cu); }
            println!("case {k}.{c} {kind} {r} {cu}");
        }
    }
    let avg = |v: &Vec<u64>| v.iter().sum::<u64>() / v.len() as u64;
    eprintln!("verify CU (valid): avg {} min {} max {} | stage CU avg {}", avg(&valid), valid.iter().min().unwrap(), valid.iter().max().unwrap(), avg(&stage_cu));
}
