// Fixtures for the local bench: real Falcon-512 keys and signatures (@noble/post-quantum), each with altered copies
// (bit flips, another message, a changed nonce, bad header, nonzero padding, random bodies, all-zero and all-one bodies,
// truncations, stray tail bits), plus crafted bodies that end exactly at, or run past, the 625-byte limit.
//
//   node fixtures.mjs [keys=4] [signatures per key=8] [out=fixtures.json]
const { falcon512 } = await import('@noble/post-quantum/falcon.js');
const { writeFileSync } = await import('node:fs');
const hex = (b) => Buffer.from(b).toString('hex');
const KEYS = Number(process.argv[2] ?? 4), TRIALS = Number(process.argv[3] ?? 8);
const keys = [];
for (let k = 0; k < KEYS; k++) {
  const key = falcon512.keygen(crypto.getRandomValues(new Uint8Array(48)));
  const cases = [];
  for (let t = 0; t < TRIALS; t++) {
    const msg = crypto.getRandomValues(new Uint8Array(32));
    const raw = falcon512.sign(msg, key.secretKey);
    const sig = new Uint8Array(666); sig.set(raw);
    cases.push({ kind: 'valid', msg: hex(msg), sig: hex(sig) });
    const s1 = Uint8Array.from(sig); s1[41 + Math.floor(Math.random() * (raw.length - 41))] ^= 1 << Math.floor(Math.random() * 8); cases.push({ kind: 'bitflip', msg: hex(msg), sig: hex(s1) });
    const m2 = Uint8Array.from(msg); m2[t % 32] ^= 1; cases.push({ kind: 'othermsg', msg: hex(m2), sig: hex(sig) });
    const s3 = Uint8Array.from(sig); s3[1 + (t % 40)] ^= 0x80; cases.push({ kind: 'nonce', msg: hex(msg), sig: hex(s3) });
    const s4 = Uint8Array.from(sig); s4[0] = 0x3a; cases.push({ kind: 'header', msg: hex(msg), sig: hex(s4) });
    const s5 = Uint8Array.from(sig); s5[665] = 1; cases.push({ kind: 'padding', msg: hex(msg), sig: hex(s5) });
    const raw41 = raw.length; const s7 = Uint8Array.from(sig); s7.fill(0, 41); cases.push({ kind: 'zeros', msg: hex(msg), sig: hex(s7) });
    const s8 = Uint8Array.from(sig); s8.fill(0xff, 41); cases.push({ kind: 'ones', msg: hex(msg), sig: hex(s8) });
    const s9 = Uint8Array.from(sig); s9.fill(0, raw41 - 3); cases.push({ kind: 'trunc', msg: hex(msg), sig: hex(s9) });
    const s10 = Uint8Array.from(sig); s10[raw41 - 1] ^= 1; cases.push({ kind: 'lastbit', msg: hex(msg), sig: hex(s10) });
    const s11 = Uint8Array.from(sig); s11[raw41 - 1 + (t % 3)] = 0x01 << (t % 8); cases.push({ kind: 'tailbit', msg: hex(msg), sig: hex(s11) });
    const s12 = Uint8Array.from(sig); for (let i = 41 + (t * 37) % 400; i < 41 + (t * 37) % 400 + 3; i++) s12[i] = 0; cases.push({ kind: 'zerorun', msg: hex(msg), sig: hex(s12) });
    const s6 = Uint8Array.from(sig); for (let i = 41; i < 666; i++) s6[i] = Math.random() * 256 | 0; cases.push({ kind: 'garbage', msg: hex(msg), sig: hex(s6) });
  }
  keys.push({ pk: hex(key.publicKey), cases });
}
writeFileSync(process.argv[4] ?? 'fixtures.json', JSON.stringify({ keys }));
console.log(`${KEYS} keys, ${KEYS * TRIALS * 13} cases`);
// Crafted bodies at the 625-byte boundary: x coefficients of 10 bits (unary "01") and the rest of 9 bits ("1").
const data = JSON.parse((await import('node:fs')).readFileSync(process.argv[4] ?? 'fixtures.json', 'utf8'));
function body(tenBit, lowBits) {
  const bits = [];
  for (let i = 0; i < 512; i++) {
    const low = lowBits(i);
    bits.push(0, ...[6, 5, 4, 3, 2, 1, 0].map((b) => (low >> b) & 1));
    if (i < tenBit) bits.push(0, 1); else bits.push(1);
  }
  const out = new Uint8Array(625 + 8);
  bits.forEach((b, i) => { if (b) out[i >> 3] |= 0x80 >> (i & 7); });
  return { len: Math.ceil(bits.length / 8), bytes: out.subarray(0, 625) };
}
for (const [kind, x] of [['exact', 392], ['over1', 393], ['over', 512], ['under', 100]]) {
  const { len, bytes } = body(x, (i) => (i * 37) % 128);
  const sig = new Uint8Array(666); sig[0] = 0x39; sig.set(crypto.getRandomValues(new Uint8Array(40)), 1); sig.set(bytes, 41);
  data.keys[0].cases.push({ kind: `${kind}${len}`, msg: hex(crypto.getRandomValues(new Uint8Array(32))), sig: hex(sig) });
}
writeFileSync(process.argv[4] ?? 'fixtures.json', JSON.stringify(data));
