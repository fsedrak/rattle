#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Checks all proofs, then compares the model with this arm64 Mac.
set -euo pipefail
cd "$(dirname "$0")"
(cd ../lean && lake build --wfail)
./example.sh
./antt.sh
./programs.sh
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
clang -O1 -Wall -o "$work/syscalls" syscalls.c
"$work/syscalls" 300000
./run.sh
echo "All checks passed."
