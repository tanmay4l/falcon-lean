// Stage the same keys with the Rust verifier and the Lean one: the staging accounts must hold the same bytes; then
// refusals, verify against the Lean-staged key, and close.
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
const { AccountRole: R } = kit;
const big = (_, v) => (typeof v === 'bigint' ? String(v) : v);
async function run(instructions, simulate, signers = []) {
  const { value: bh } = await rpc.getLatestBlockhash({ commitment: 'confirmed' }).send();
  const all = new Map([[payer.address, payer], ...signers.map((s) => [s.address, s])]);
  const m = kit.pipe(kit.createTransactionMessage({ version: 1 }), (x) => kit.setTransactionMessageFeePayerSigner(payer, x),
    (x) => kit.setTransactionMessageLifetimeUsingBlockhash(bh, x),
    (x) => kit.setTransactionMessageConfig({ computeUnitLimit: 1_400_000, loadedAccountsDataSizeLimit: 64 * 1024 * 1024 }, x),
    (x) => kit.appendTransactionMessageInstructions(instructions.map((ix) => ({ ...ix, accounts: ix.accounts.map((a) =>
      (a.role === R.WRITABLE_SIGNER || a.role === R.READONLY_SIGNER) && all.has(a.address) ? { ...a, signer: all.get(a.address) } : a) })), x));
  const t = await kit.signTransactionMessageWithSigners(m);
  const wire = kit.getBase64EncodedWireTransaction(t);
  const r = await rpc.simulateTransaction(wire, { encoding: 'base64', replaceRecentBlockhash: true, sigVerify: false }).send();
  if (simulate || r.value.err) return { err: r.value.err ? JSON.stringify(r.value.err, big) : null, units: Number(r.value.unitsConsumed), logs: r.value.logs };
  await rpc.sendTransaction(wire, { encoding: 'base64', preflightCommitment: 'confirmed' }).send();
  const sig = kit.getSignatureFromTransaction(t);
  for (let i = 0; i < 60; i++) { const { value: [s] } = await rpc.getSignatureStatuses([sig]).send(); if (s?.confirmationStatus === 'confirmed' || s?.confirmationStatus === 'finalized') return { err: s.err ? JSON.stringify(s.err, big) : null, units: Number(r.value.unitsConsumed) }; await new Promise((r) => setTimeout(r, 800)); }
}
const read = async (a) => { const v = (await rpc.getAccountInfo(a, { encoding: 'base64', commitment: 'confirmed' }).send()).value; return v && { owner: v.owner, lamports: v.lamports, data: Buffer.from(v.data[0], 'base64') }; };
const pda = (program, key) => kit.getProgramDerivedAddress({ programAddress: program, seeds: [new TextEncoder().encode('prepared'), sha256(key)] });
const stage = (program, staging, key, bump, system = SYSTEM, payerRole = R.WRITABLE_SIGNER) => ({ programAddress: program,
  data: Uint8Array.from([1, ...key, ...(bump === undefined ? [] : [bump])]),
  accounts: [{ address: payer.address, role: payerRole }, { address: staging, role: R.WRITABLE }, { address: system, role: R.READONLY }] });
const close = (program, staging, who = payer.address, role = R.WRITABLE_SIGNER) => ({ programAddress: program, data: Uint8Array.of(2),
  accounts: [{ address: staging, role: R.WRITABLE }, { address: who, role }] });
let pass = 0, fail = 0;
const check = (what, ok, detail = '') => { if (ok) pass++; else { fail++; console.log('FAIL', what, detail); } };
for (let i = 0; i < Number(process.env.KEYS ?? 3); i++) {
  const k = falcon512.keygen(crypto.getRandomValues(new Uint8Array(48)));
  const [rs] = await pda(RUST, k.publicKey);
  const [ls, bump] = await pda(LEAN, k.publicKey);
  const a = await run([stage(RUST, rs, k.publicKey)], false);
  const b = await run([stage(LEAN, ls, k.publicKey, bump)], false);
  check('both stage', !a.err && !b.err, `${a.err} ${b.err} ${(b.logs ?? []).slice(-2)}`);
  const [ra, la] = [await read(rs), await read(ls)];
  check('same staging bytes', ra && la && ra.data.equals(la.data) && ra.data.length === 1088, `${ra?.data.length} ${la?.data.length}`);
  check('Lean staging owned by Lean verifier, rent-exempt', la?.owner === LEAN && la.lamports === ra.lamports, `${la?.owner} ${la?.lamports} ${ra?.lamports}`);
  if (i === 0) console.log('stage CU: lean', b.units, 'rust', a.units);
  // Re-staging the same key is allowed (contents are deterministic).
  check('restage same key', !(await run([stage(LEAN, ls, k.publicKey, bump)], true)).err);
  // A signature verifies against the Lean-staged key, through the Lean verifier.
  const d = crypto.getRandomValues(new Uint8Array(32)); const s = new Uint8Array(666); s.set(falcon512.sign(d, k.secretKey));
  const v = await run([{ programAddress: LEAN, accounts: [{ address: ls, role: R.READONLY }], data: Uint8Array.from([0, 64, 0, 0, 0, ...d, ...s]) }], true);
  check('verify with Lean-staged key', !v.err, v.err);
  // Refusals.
  const k2 = falcon512.keygen(crypto.getRandomValues(new Uint8Array(48)));
  const [ls2, bump2] = await pda(LEAN, k2.publicKey);
  const wrongBump = await run([stage(LEAN, ls2, k2.publicKey, (bump2 + 1) & 255)], true);
  check('wrong bump refused', !!wrongBump.err, 'accepted');
  const otherKeyInto = await run([stage(LEAN, ls, k2.publicKey, bump2)], true);
  check('another key into an existing staging account refused (InvalidSeeds)', otherKeyInto.err?.includes('InvalidSeeds'), otherKeyInto.err);
  const badHeader = Uint8Array.from(k2.publicKey); badHeader[0] = 0x0a;
  const hdr = [await run([stage(RUST, (await pda(RUST, badHeader))[0], badHeader)], true), await run([stage(LEAN, (await pda(LEAN, badHeader))[0], badHeader, (await pda(LEAN, badHeader))[1])], true)];
  check('bad header: same error', hdr[0].err === hdr[1].err, `${hdr[0].err} ${hdr[1].err}`);
  const bigCoeff = Uint8Array.from(k2.publicKey); bigCoeff[1] = 0xff; bigCoeff[2] = 0xff;
  const bc = [await run([stage(RUST, (await pda(RUST, bigCoeff))[0], bigCoeff)], true), await run([stage(LEAN, (await pda(LEAN, bigCoeff))[0], bigCoeff, (await pda(LEAN, bigCoeff))[1])], true)];
  check('coefficient >= q: same error', bc[0].err === bc[1].err, `${bc[0].err} ${bc[1].err}`);
  const ns = [await run([stage(RUST, (await pda(RUST, k2.publicKey))[0], k2.publicKey, undefined, SYSTEM, R.WRITABLE)], true), await run([stage(LEAN, ls2, k2.publicKey, bump2, SYSTEM, R.WRITABLE)], true)];
  check('payer not signer: same error', ns[0].err === ns[1].err, `${ns[0].err} ${ns[1].err}`);
  // Re-staging a key someone else staged keeps their payer: the second payer cannot close it and take the rent.
  const first = await kit.generateKeyPairSigner();
  await run([{ programAddress: SYSTEM, data: Uint8Array.from([2, 0, 0, 0, ...new Uint8Array(new BigUint64Array([30_000_000n]).buffer)]),
    accounts: [{ address: payer.address, role: R.WRITABLE_SIGNER }, { address: first.address, role: R.WRITABLE }] }], false);
  const k3 = falcon512.keygen(crypto.getRandomValues(new Uint8Array(48)));
  const [rs3] = await pda(RUST, k3.publicKey); const [ls3, bump3] = await pda(LEAN, k3.publicKey);
  const byFirst = (ix) => ({ ...ix, accounts: ix.accounts.map((a, i) => (i === 0 ? { address: first.address, role: R.WRITABLE_SIGNER } : a)) });
  const st = [await run([byFirst(stage(RUST, rs3, k3.publicKey))], false, [first]), await run([byFirst(stage(LEAN, ls3, k3.publicKey, bump3))], false, [first])];
  check('first payer stages', !st[0].err && !st[1].err, `${st[0].err} ${st[1].err}`);
  const re = [await run([stage(RUST, rs3, k3.publicKey)], false), await run([stage(LEAN, ls3, k3.publicKey, bump3)], false)];
  check('second payer re-stages the same key', !re[0].err && !re[1].err, `${re[0].err} ${re[1].err}`);
  const [r3, l3] = [await read(rs3), await read(ls3)];
  const firstKey = kit.getAddressEncoder().encode(first.address);
  check('the first payer stays recorded', Buffer.from(r3.data.subarray(32, 64)).equals(Buffer.from(firstKey)) && Buffer.from(l3.data.subarray(32, 64)).equals(Buffer.from(firstKey)));
  check('identical staging bytes after re-staging', r3.data.equals(l3.data));
  const steal = [await run([close(RUST, rs3)], true), await run([close(LEAN, ls3)], true)];
  check('second payer cannot close it: same error', steal[0].err === steal[1].err && !!steal[1].err, `${steal[0].err} ${steal[1].err}`);
  const back = [await run([close(RUST, rs3, first.address)], false, [first]), await run([close(LEAN, ls3, first.address)], false, [first])];
  check('the first payer closes it', !back[0].err && !back[1].err, `${back[0].err} ${back[1].err}`);
  // Close: someone else cannot take the rent; the payer can.
  const other = await kit.generateKeyPairSigner();
  const wrong = [await run([close(RUST, rs, other.address)], true, [other]), await run([close(LEAN, ls, other.address)], true, [other])];
  check('close by another payer: same error', wrong[0].err === wrong[1].err && !!wrong[1].err, `${wrong[0].err} ${wrong[1].err}`);
  const unsigned = [await run([close(RUST, rs, payer.address, R.WRITABLE)], true), await run([close(LEAN, ls, payer.address, R.WRITABLE)], true)];
  check('close unsigned: same error', unsigned[0].err === unsigned[1].err, `${unsigned[0].err} ${unsigned[1].err}`);
  const before = (await read(payer.address)).lamports;
  const c = [await run([close(RUST, rs)], false), await run([close(LEAN, ls)], false)];
  check('both close', !c[0].err && !c[1].err, `${c[0].err} ${c[1].err}`);
  const after = await read(ls);
  check('Lean staging emptied', !after || (after.lamports === 0n && after.data.every((x) => x === 0)), JSON.stringify(after?.lamports, big));
}
console.log(`${pass} passed, ${fail} failed`);
