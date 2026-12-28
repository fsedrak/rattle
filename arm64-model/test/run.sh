#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Runs random cases on this Mac and compares them with the model.
# usage: run.sh [BATCHES [CASES [FIRST_SEED]]]
set -euo pipefail
cd "$(dirname "$0")/../lean"
[[ $(uname -sm) == "Darwin arm64" ]] || { echo "This test needs an arm64 Mac."; exit 2; }
batches=${1:-8} cases=${2:-100000} seed=${3:-1}
lake build arm64-check
check=$PWD/.lake/build/bin/arm64-check
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
clang -O1 -Wall -o "$work/run" ../test/run.c
batch() {
  "$check" gen "$work/$1.cases" "$1" "$cases"
  "$work/run" "$work/$1.cases" "$work/$1.results"
  "$check" check "$work/$1.cases" "$work/$1.results"
  rm "$work/$1.cases" "$work/$1.results"
}
jobs=()
for ((i = seed; i < seed + batches; i++)); do batch "$i" & jobs+=($!); done
status=0
for job in "${jobs[@]}"; do wait "$job" || status=1; done
exit $status
