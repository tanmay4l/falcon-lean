#!/usr/bin/env node
// Check that the programs deployed on Devnet are byte for byte the ELFs in out/ (scripts/build.sh): read each program's
// ProgramData account, take the code after the 45-byte header, and compare its SHA-256 with expected.sha256 (the rest
// of the account must be zero). No dependencies. RPC: a Devnet endpoint (default the public one).
import { createHash } from 'node:crypto';
import { readFileSync, statSync } from 'node:fs';

const rpc = process.env.RPC ?? 'https://api.devnet.solana.com';
const root = new URL('..', import.meta.url).pathname;
const deployed = { 'out/falcon_guard_lean.so': '4mFX3xLwiEb8jCj7ZSfm3KoVukB9L2wxrSwrdDa5WxJs', 'out/falcon_verifier_lean.so': '6Sq8H75LVtFwJRx7Ahf8JX8rAf9kwpp6Uo3ZNGvK5Gbq' };
const ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
const base58 = (bytes) => {
  let n = BigInt('0x' + Buffer.from(bytes).toString('hex')); let out = '';
  while (n > 0n) { out = ALPHABET[Number(n % 58n)] + out; n /= 58n; }
  for (const b of bytes) { if (b !== 0) break; out = '1' + out; }
  return out;
};
const account = async (address) => {
  const res = await fetch(rpc, { method: 'POST', headers: { 'content-type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'getAccountInfo', params: [address, { encoding: 'base64' }] }) });
  const { result } = await res.json();
  return Buffer.from(result.value.data[0], 'base64');
};
let ok = true;
for (const line of readFileSync(`${root}/expected.sha256`, 'utf8').trim().split('\n')) {
  const [expected, file] = line.split(/\s+/);
  const program = deployed[file];
  const programData = base58((await account(program)).subarray(4, 36));
  const code = (await account(programData)).subarray(45);
  const length = statSync(`${root}/${file}`).size;
  const hash = createHash('sha256').update(code.subarray(0, length)).digest('hex');
  const rest = code.subarray(length).every((b) => b === 0);
  const match = hash === expected && rest;
  ok &&= match;
  console.log(`${match ? 'OK  ' : 'DIFF'} ${program} ${hash}${rest ? '' : ' (nonzero bytes after the code)'}`);
}
process.exit(ok ? 0 : 1);
