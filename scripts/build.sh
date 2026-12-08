#!/usr/bin/env bash
# Build the guard (with its proofs) and the verifier, audit the proofs' axioms, compile both programs to certified sBPF
# v3 ELFs in out/, and check them against expected.sha256 (the programs deployed on Devnet). Run scripts/setup.sh first.
set -euo pipefail
cd "$(dirname "$0")/.."
svm=$PWD/.lean-svm
mkdir -p out
(cd guard && lake build)
(cd guard && LEAN_PATH=$svm/.lake/build/lib/lean:.lake/build/lib/lean lean ../scripts/census.lean)
(cd verifier && lake build)
compile() { # project module entrypoint output
  (cd "$1" && LEAN_PATH=$svm/.lake/build/lib/lean:.lake/build/lib/lean \
    "$svm/.lake/build/bin/lean-svm" build "$2" "$3" -o "../out/$4" --certify | grep -E "ELF .so size|refinement")
}
compile guard FalconGuardLean FalconGuardLean.Guard.entrypoint falcon_guard_lean.so
compile verifier FalconVerifierLean.Program FalconVerifierLean.Program.entrypoint falcon_verifier_lean.so
sha256sum -c expected.sha256 2>/dev/null || shasum -a 256 -c expected.sha256
