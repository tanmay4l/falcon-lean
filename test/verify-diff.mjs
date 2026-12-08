// The same Verify requests to the Rust verifier and the Lean verifier on Devnet: every outcome (success or the exact
// error) must match. Fresh Falcon-512 keys are staged through the Rust verifier; each gets valid and altered signatures.
import { readFileSync } from 'node:fs';
import { homedir } from 'node:os';
const kit = await import('@solana/kit');
const { falcon512 } = await import('@noble/post-quantum/falcon.js');
const { sha256 } = await import('@noble/hashes/sha2.js');
// RPC: a Devnet endpoint (default the public one); PAYER: a funded Devnet keypair file (default ~/.config/solana/id.json).
const rpc = kit.createSolanaRpc(process.env.RPC ?? 'https://api.devnet.solana.com');
const payer = await kit.createKeyPairSignerFromBytes(Uint8Array.from(JSON.parse(readFileSync(process.env.PAYER ?? `${homedir()}/.config/solana/id.json`, 'utf8'))));
// REF: the Rust verifier (reference/falcon-verifier) on Devnet; argv[2] or LEAN: the Lean verifier (default: the live one).
const RUST = kit.address(process.env.REF ?? '8oBzbcGeYWPmX1VFiA9WFUJ9eaaeHCyTJPTVmtfpL4Z1');
const LEAN = kit.address(process.argv[2] ?? process.env.LEAN ?? '6Sq8H75LVtFwJRx7Ahf8JX8rAf9kwpp6Uo3ZNGvK5Gbq');
const SYSTEM = kit.address('11111111111111111111111111111111');
const big = (_, v) => (typeof v === 'bigint' ? String(v) : v);
async function run(instructions, simulate) {
  const { value: bh } = await rpc.getLatestBlockhash({ commitment: 'confirmed' }).send();
  const m = kit.pipe(kit.createTransactionMessage({ version: 1 }), (x) => kit.setTransactionMessageFeePayerSigner(payer, x),
    (x) => kit.setTransactionMessageLifetimeUsingBlockhash(bh, x),
    (x) => kit.setTransactionMessageConfig({ computeUnitLimit: 1_400_000, loadedAccountsDataSizeLimit: 64 * 1024 * 1024 }, x),
    (x) => kit.appendTransactionMessageInstructions(instructions.map((ix) => ({ ...ix, accounts: ix.accounts.map((a) => a.address === payer.address ? { ...a, signer: payer } : a) })), x));
  const t = await kit.signTransactionMessageWithSigners(m);
  const wire = kit.getBase64EncodedWireTransaction(t);
  const r = await rpc.simulateTransaction(wire, { encoding: 'base64', replaceRecentBlockhash: true, sigVerify: false }).send();
  if (simulate || r.value.err) return { err: r.value.err ? JSON.stringify(r.value.err, big) : null, units: Number(r.value.unitsConsumed), logs: r.value.logs };
  await rpc.sendTransaction(wire, { encoding: 'base64', preflightCommitment: 'confirmed' }).send();
  const sig = kit.getSignatureFromTransaction(t);
  for (let i = 0; i < 60; i++) { const { value: [s] } = await rpc.getSignatureStatuses([sig]).send(); if (s?.confirmationStatus) return { err: s.err ? JSON.stringify(s.err, big) : null }; await new Promise((r) => setTimeout(r, 800)); }
}
const verifyIx = (program, account, offset, digest, sig) => ({ programAddress: program, accounts: [{ address: account, role: kit.AccountRole.READONLY }],
  data: Uint8Array.from([0, offset & 255, (offset >> 8) & 255, 0, 0, ...digest, ...sig]) });
const pad = (s) => { const p = new Uint8Array(666); p.set(s); return p; };
// Fresh keys, staged by the Rust verifier: the prepared key is at offset 64 of each staging account.
const keys = [];
const staged = [];
for (let i = 0; i < Number(process.env.KEYS ?? 4); i++) {
  const k = falcon512.keygen(crypto.getRandomValues(new Uint8Array(48)));
  const [staging] = await kit.getProgramDerivedAddress({ programAddress: RUST, seeds: [new TextEncoder().encode('prepared'), sha256(k.publicKey)] });
  const r = await run([{ programAddress: RUST, data: Uint8Array.from([1, ...k.publicKey]), accounts: [{ address: payer.address, role: kit.AccountRole.WRITABLE_SIGNER },
    { address: staging, role: kit.AccountRole.WRITABLE }, { address: SYSTEM, role: kit.AccountRole.READONLY }] }], false);
  if (r.err) throw new Error('stage failed ' + r.err);
  keys.push({ key: k, account: staging, offset: 64 }); staged.push(staging);
}
let same = 0, diff = 0; const leanUnits = [], rustUnits = [];
for (const { key, account, offset } of keys) {
  for (let trial = 0; trial < Number(process.env.TRIALS ?? 6); trial++) {
    const digest = crypto.getRandomValues(new Uint8Array(32));
    const sig = pad(falcon512.sign(digest, key.secretKey));
    const cases = [['valid', digest, sig]];
    const t1 = Uint8Array.from(sig); t1[41 + Math.floor(Math.random() * 500)] ^= 1 << Math.floor(Math.random() * 8); cases.push(['bit flip in s2', digest, t1]);
    const d2 = Uint8Array.from(digest); d2[trial % 32] ^= 1; cases.push(['other message', d2, sig]);
    const t3 = Uint8Array.from(sig); t3[1 + (trial % 40)] ^= 0x80; cases.push(['nonce changed', digest, t3]);
    const t4 = Uint8Array.from(sig); t4[0] = 0x3a; cases.push(['bad header', digest, t4]);
    const t5 = Uint8Array.from(sig); t5[665] = 1; cases.push(['nonzero padding', digest, t5]);
    for (const [what, d, s] of cases) {
      const [a, b] = await Promise.all([run([verifyIx(RUST, account, offset, d, s)], true), run([verifyIx(LEAN, account, offset, d, s)], true)]);
      if (a.err === b.err) same++; else { diff++; console.log('MISMATCH', what, 'rust', a.err, 'lean', b.err, (b.logs ?? []).slice(-2)); }
      if (what === 'valid') { leanUnits.push(b.units); rustUnits.push(a.units); }
    }
  }
}
// Bad offset / bad key bytes: an offset past the data, and the staging account's header bytes read as a "key".
for (const [what, off] of [['offset past the data', 2000], ['header bytes as a key', 2]]) {
  const sig = pad(falcon512.sign(new Uint8Array(32), keys[0].key.secretKey));
  const [a, b] = await Promise.all([run([verifyIx(RUST, keys[0].account, off, new Uint8Array(32), sig)], true), run([verifyIx(LEAN, keys[0].account, off, new Uint8Array(32), sig)], true)]);
  if (a.err === b.err) same++; else { diff++; console.log('MISMATCH', what, 'rust', a.err, 'lean', b.err); }
}
// Close the staged keys (rent back to the payer).
for (const staging of staged) await run([{ programAddress: RUST, data: Uint8Array.of(2), accounts: [{ address: staging, role: kit.AccountRole.WRITABLE }, { address: payer.address, role: kit.AccountRole.WRITABLE_SIGNER }] }], false);
console.log(`${same} same outcome, ${diff} different`);
const avg = (a) => Math.round(a.reduce((x, y) => x + y, 0) / a.length);
console.log('valid signature CU: rust avg', avg(rustUnits), ' lean avg', avg(leanUnits), ' lean max', Math.max(...leanUnits));
