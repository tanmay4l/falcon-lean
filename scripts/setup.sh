#!/usr/bin/env bash
# Fetch lean-svm at the pinned commit into .lean-svm and build its library and compiler.
set -euo pipefail
cd "$(dirname "$0")/.."
commit=$(cat LEAN_SVM_COMMIT)
[ -d .lean-svm ] || git clone -q https://github.com/aeyakovenko/lean-svm.git .lean-svm
git -C .lean-svm fetch -q origin
git -C .lean-svm checkout -q "$commit"
(cd .lean-svm && lake build LeanSVM lean-svm)
