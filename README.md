# falcon-lean

A Falcon-512 guard for Solana written in Lean 4 and compiled to sBPF with
[lean-svm](https://github.com/aeyakovenko/lean-svm), with kernel-checked proofs about the code that runs on chain.

The guard lets a Falcon-512 key, instead of an Ed25519 key, control a Solana account: an account owned by the guard
can sign an instruction only after a valid Falcon signature over that exact instruction, at the account's current
nonce, before its expiry. It is the authority layer of [Quantperp](https://app.quantperp.fun), a perps terminal on
[percolator-lean](https://github.com/aeyakovenko/percolator-lean), and runs on Devnet.

There are two programs, both Lean:

- **guard/** checks every rule: account layout and ownership, nonce, expiry, which programs and instructions an
  account may sign for, 2-of-3 accounts, key rotation and batches. It asks the verifier whether a signature is valid
  and signs only if it says yes.
- **verifier/** checks one Falcon-512 signature (SHAKE256 hash-to-point, signature decompression, NTT mod 12289 and the
  norm bound) against a prepared public key, and prepares public keys at registration.

> **Not audited. Devnet only.** The proofs cover the stated properties of the code under the stated assumptions (see
> [What is assumed](#what-is-assumed)), not every possible bug.

## Deployed on Devnet

| Program | Address | ELF SHA-256 |
| --- | --- | --- |
| Guard | `4mFX3xLwiEb8jCj7ZSfm3KoVukB9L2wxrSwrdDa5WxJs` | `0035cec6138ae78a38d354eba4f728c816a4d94a8e52f1f2cf5431dca03898e6` |
| Verifier | `6Sq8H75LVtFwJRx7Ahf8JX8rAf9kwpp6Uo3ZNGvK5Gbq` | `e3d7704402b06cfadc756f4657ac08917397028fdf63540fef235851fd5a6325` |

Both builds are certified by lean-svm (`--certify`: the shipped ELF is the translation-validated one). Both programs'
upgrade authority is a 2-of-3 Falcon account of the guard itself (`6L9sf6KEe4nzFFfm38EGf1tqpaw26gDRvX16NdFhoWxN`), so
new code needs two Falcon signatures.

To rebuild both programs and compare them with what is deployed:

```sh
scripts/setup.sh                 # lean-svm at the commit in LEAN_SVM_COMMIT
scripts/build.sh                 # proofs, axiom census, certified ELFs in out/, checked against expected.sha256
node scripts/check-deployed.mjs  # the deployed code against out/ (RPC=<devnet endpoint> to use your own)
```

## What is proven

On the guard's own definitions in [guard/FalconGuardLean/Guard.lean](guard/FalconGuardLean/Guard.lean), the ones
lean-svm compiles, in [guard/FalconGuardLean/Proofs](guard/FalconGuardLean/Proofs). Every theorem depends only on
`propext`, `Classical.choice` and `Quot.sound` (`scripts/build.sh` runs the census); none uses `sorry`,
`native_decide` or a new axiom.

| Theorem | Statement |
| --- | --- |
| `executeOne_checked` | A successful Execute, Stage or Approve had an authority owned by the guard and writable, an allowed target, the pinned verifier as its last account, the signed nonce equal to the stored one, the slot within the signed expiry, upgrades only from 2-of-3 accounts and single-key accounts only executing. |
| `digest_ok` | The digest the signature covers is SHA-256 of exactly the domain, guard, authority, nonce, expiry, target, every account key and flag, and the payload, as they were in memory. |
| `verifyCpi_ok` | A successful verifier call means the verifier returned success on the authority account (read-only), the stored key's offset, those 32 digest bytes and the signature bytes. |
| `executeOne_signed` | Together: if the verifier is sound, a successful Execute, Stage or Approve carried a signature the verifier accepts with the stored key over SHA-256 of that exact message. |
| `executeOne_advances_nonce` | A successful Execute or Approve leaves the stored nonce exactly one higher, whatever the action. The program it calls cannot change the authority's data (`invokeTarget_preserves_authority`). |
| `executeBatch_checked`, `batchDigest_ok`, `executeBatch_signed` | The same for ExecuteBatch: its checks, its digest over every item, and its signature. |
| `executeBatch_bumps_nonce` | A successful ExecuteBatch writes the stored nonce plus one before any item runs. |

## What is assumed

- **The verifier is sound** (`VerifierSound`): the program at the verifier's address returns success on a Verify
  instruction only for a valid Falcon-512 signature. The verifier's Falcon arithmetic is **tested, not proven** (below).
- **The input layout** (`ExecuteLayout`, `NonceLayout`, `BatchLayout`): instruction data, account keys and account data
  sit in the serialized input above the stack, account views in the entrypoint's frame, and distinct accounts in
  disjoint regions, as the runtime lays them out.
- **lean-svm**: its model of the runtime (memory, syscalls, CPI) and its compiler, as lean-svm states them.

Not proven: that the nonce is still exactly one higher after every item of a batch. In lean-svm's CPI model a callee
that owns a writable account may set its recorded data length freely, which the runtime caps at the original plus
10 KiB; proving it needs that cap as one more stated assumption.

## How the verifier is tested

The verifier follows [solana-falcon512](https://github.com/blueshift-gg/solana-falcon512) (Blueshift, MIT): the same
steps, the same NTT twiddle definitions, the same prepared-key format, so keys prepared by either work with both.
[verifier/gen/falcon_ref.py](verifier/gen/falcon_ref.py) is a plain Python version of those steps: it reproduces a
prepared key stored on Devnet byte for byte and agrees with `@noble/post-quantum` on valid and altered signatures.

On Devnet, [test/](test) sends the same requests to the Lean verifier and to the Rust verifier in
[reference/falcon-verifier](reference/falcon-verifier) (a thin program over solana-falcon512), and every outcome
must match, success or the exact error:

- `verify-diff.mjs`: valid signatures from freshly staged keys, flipped bits in the signature, other messages, changed
  nonces, bad headers, nonzero padding, an offset past the data, bytes that are not a key (146 of 146 the same at the
  deployed build);
- `stage-diff.mjs`: staging the same key gives byte-identical staging accounts; a signature verifies against a key
  staged by the Lean verifier; bad headers, coefficients ≥ q, unsigned payers, wrong bumps and another key's staging
  account are refused; staging a key again leaves it and its recorded payer unchanged; closing pays the rent back only
  to the payer who staged (60 of 60).

```sh
cd test && npm install
PAYER=<devnet keypair> RPC=<devnet endpoint> npm run verify
PAYER=<devnet keypair> RPC=<devnet endpoint> npm run stage
```

[test/bench](test/bench) runs a verifier build locally on LiteSVM, without a network: it stages fixture keys and runs
valid, altered and crafted signatures (decompression edge cases included), printing each outcome and its compute
units. Two builds behave the same when their outputs match with the units removed; every optimization of the verifier
was kept only if it matched the previous build on every case (3,916 cases, 300 of them valid signatures).

```sh
cd test/bench && node fixtures.mjs 12 25 fixtures.json
cargo run --release -- ../../out/falcon_verifier_lean.so fixtures.json
```

The reference build deployed at `8oBzbcGeYWPmX1VFiA9WFUJ9eaaeHCyTJPTVmtfpL4Z1` was built from this source with
`cargo build-sbf --tools-version v1.54 --arch v3`; Rust embeds source paths, so a rebuild elsewhere has another hash.

The guard was compared the same way, with the Rust guard it replaced, on a 38-step Devnet scenario (registration,
trades, one-signature batches, withdrawals, key rotation, 2-of-3 accounts and every refusal); that scenario uses
Quantperp's client and is not in this repository.

## Compute

| | Lean | Rust (solana-falcon512) |
| --- | --- | --- |
| Verify one signature | ~199,000 CU | ~175,000 CU |
| Stage a public key | ~62,000 CU | ~55,000–61,000 CU |
| Register an account (guard and verifier) | ~70,000 CU | |

Of the verifier's ~199k, hash-to-point (SHAKE256) takes ~97k, the NTTs with the product by the key ~65k, decompression
~25k and the rest (account checks, the norm) ~12k. It keeps NTT values unreduced as solana-falcon512 does (64-bit, with
offsets that are multiples of q), fuses the passes around the product and the norm, uses solana-shake's lane
complementing for Keccak, and decodes the unary part of each coefficient with a table instead of bit by bit.

## Interface

Instruction data starts with a tag. Every instruction that carries a signature has the verifier as its last account.

| Tag | Instruction | Accounts | Data |
| --- | --- | --- | --- |
| 0 | Register | payer, authority PDA, System Program, staging PDA, verifier | realm, 897-byte public key, authority bump, staging bump |
| 1 | Execute | authority, target program, its accounts, verifier | nonce, expiry, 666-byte signature, account count, flags, payload |
| 2 | RegisterQuorum | payer, 2-of-3 PDA, System Program, three member accounts | realm, three key fingerprints, bump |
| 3, 4 | Stage, Approve | as Execute | member index, then as Execute |
| 5 | ExecuteBatch | authority, then per instruction its target and accounts, verifier | nonce, expiry, signature, count, then per instruction its account count, flags, length and data |

The authority is the PDA `["falcon-portfolio", realm, SHA-256(public key)]`. Differences from the Rust guard, by
necessity: lean-svm cannot derive a PDA, so the guard takes bumps in the data (clients use the canonical bump; the
runtime checks the seeds whenever the guard signs) and the verifier takes the staging account's bump.

## Layout

```
guard/       the guard (FalconGuardLean/Guard.lean) and its proofs (FalconGuardLean/Proofs)
verifier/    the verifier (FalconVerifierLean); gen/ holds the Keccak round generator and the Python reference
reference/   the Rust verifier the tests compare against
test/        Devnet comparisons with the Rust verifier; bench/ measures a build locally
scripts/     setup, build and deployed-code checks
```

## License

Apache-2.0. See [NOTICE](NOTICE) for the work this builds on.
