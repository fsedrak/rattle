#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Compiles example/sum.c and checks that its machine code is the `code` of lean/Example/Sum.lean.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
clang -O1 -o "$work/sum" example/sum.c
[[ $("$work/sum") == 26 ]] || { echo "sum.c prints the wrong number"; exit 1; }
xcrun llvm-objdump -d --disassemble-symbols=_sum "$work/sum" |
  awk '/^ *[0-9a-f]+:/ { print toupper($2) }' > "$work/compiled"
sed -n 's/.*0x\([0-9A-F]*\)#32[],] *-- .*/\1/p; s/.*0x\([0-9A-F]*\)#32\]  -- .*/\1/p' \
  lean/Example/Sum.lean | uniq > "$work/proved"
[[ -s "$work/proved" ]] && diff "$work/compiled" "$work/proved" ||
  { echo "This clang makes other code, which the proof says nothing about."; exit 1; }
echo "The $(wc -l < "$work/proved" | tr -d ' ') instructions in the executable are the ones that are proved."
