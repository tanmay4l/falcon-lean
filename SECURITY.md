# Security policy

## Reporting a problem

**Do not open a GitHub issue** for a security problem.

Use [Report a vulnerability](https://github.com/tanmay4l/falcon-lean/security/advisories/new) with a clear title, a
description and a proof of concept (a transaction or a failing test). Expect a reply within 72 hours.

## Scope

- The guard (`guard/FalconGuardLean/Guard.lean`) and the verifier (`verifier/FalconVerifierLean`) as deployed on Devnet
  at the addresses and hashes in the README.
- The proofs: a proof that does not state what the README says it states, or an assumption that is false.

The code is not audited and runs on Devnet only. There is no bug bounty.
