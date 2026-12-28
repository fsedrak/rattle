#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Compiles the two proved examples again. The machine code of `sum` must be the `code` of
# lean/Example/Sum.lean and antt/Arm64/Example/Sum.antt, and the whole file of `hello` that of the two
# files HelloFile. With --update, writes those anew. Their proofs may then need changes.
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
sed -n 's/^  0x\([0-9A-F]*\) # 32,* *-- .*/\1/p' antt/Arm64/Example/Sum.antt | diff "$work/proved" - ||
  { echo "The two versions of the proof are about other code."; exit 1; }
echo "The $(wc -l < "$work/proved" | tr -d ' ') instructions in the executable are the ones that are proved."

clang -Os -Wall -o "$work/hello" example/hello.c
python3 test/embed.py "$work/hello" hello > "$work/HelloFile.lean"
python3 test/embed.py "$work/hello" hello --antt > "$work/HelloFile.antt"
for file in lean/Example/HelloFile.lean antt/Arm64/Example/HelloFile.antt; do
  [[ ${1:-} != --update ]] || cp "$work/$(basename "$file")" "$file"
  cmp "$work/$(basename "$file")" "$file" ||
    { echo "This clang makes another file of hello.c, which the proof says nothing about."; exit 1; }
done
echo "The $(wc -c < "$work/hello" | tr -d ' ') bytes of the executable hello are the ones that are proved."

# The three ends that the theorem allows
check() { [[ $status == "$1" ]] || { echo "hello: status $status, not $1"; exit 1; }; }
status=0; "$work/hello" > "$work/out" || status=$?
check 0
[[ $(cat "$work/out") == "Hello from a proved arm64 program!" ]]
status=0; "$work/hello" >&- || status=$?
check 1
mkfifo "$work/pipe"
exec 3<> "$work/pipe"; exec 4> "$work/pipe"; exec 3>&-  # a pipe that nobody reads
status=0; "$work/hello" >&4 2> /dev/null || status=$?
check 141
echo "hello exits with 0, with 1 if its output is closed, and is killed if nobody reads."
