#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Checks the AnTT version of the model and its proofs, then that it agrees with the Lean version: on
# random instructions, on which random words are instructions, and on whole files, some of them
# damaged, with random answers from macOS. Each case is a small theorem about the AnTT version, whose
# numbers come from the Lean version. usage: antt.sh [SEED [COUNT]]
set -euo pipefail
cd "$(dirname "$0")/.."
model=$PWD
antt=${ANTT:-$model/../antt/target/release/antt}
[[ -x $antt ]] || { echo "Build AnTT first: cargo build --release in antt/, or set ANTT."; exit 2; }
seed=${1:-1} count=${2:-400}
# std and native, as for the x86 model
[[ -e ../x86-model/antt.lib ]] || ln -s ../antt/lib ../x86-model/antt.lib
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

python3 test/unfold.py
(cd antt && "$antt" fmt Arm64/Unfold.antt && "$antt" fmt --check $(find Arm64 -name '*.antt') && "$antt" check Arm64) > "$work/log" 2>&1 ||
  { cat "$work/log"; exit 1; }
tail -1 "$work/log"

(cd lean && lake build arm64-check arm64-run)
bin=$model/lean/.lake/build/bin
mkdir "$work/src"
cat > "$work/antt-project.json" <<J
{"name": "Cases", "src": "src", "native-extensions": ["nat"],
 "mounts": {"Arm64": "$model/antt", "X86": "$model/../x86-model/x86/antt"}}
J
check() {
  "$antt" check "$work/src/Lib.antt" > "$work/log" 2>&1 || return 1
}
agree() {  # NAME
  check || { echo "$1: the versions DIFFER, or a case was not decided"; cut -c1-500 "$work/log"; exit 1; }
  echo "$1: the versions agree on $(grep -c '^unfolding' "$work/src/Lib.antt") theorems"
}
# Changes the last digit of what one case expects. That case, and no other, must then fail.
notice() {  # NAME PATTERN
  python3 - "$work/src/Lib.antt" "$2" <<'P'
import re, sys
path, pattern = sys.argv[1:]
text = open(path).read()
found = re.search(pattern, text, re.M)
at = found.end(1) - 1
open(path, "w").write(text[:at] + ("1" if text[at] != "1" else "2") + text[at + 1:])
P
  if check || ! grep -q ' 1 rejected' "$work/log"
  then echo "$1: a wrong case was not noticed"; cut -c1-500 "$work/log"; exit 1
  fi
}

"$bin/arm64-check" antt "$seed" "$count" > "$work/src/Lib.antt"
agree "instructions"
notice "instructions" '^case\d+ : \(goesTo .* (\w+)\) ≡ true$'
"$bin/arm64-check" antt "$seed" 5 > "$work/src/Lib.antt"
notice "words" '^words\d+ : knows 40 \w+ (\w+) ≡ true$'

for name in hello numbers trap calls; do
  clang -O1 -fno-stack-protector -Wall -o "$work/$name" "example/$name.c"
  "$bin/arm64-run" --antt "$seed" "$work/$name" > "$work/src/Lib.antt"
  agree "the file $name"
done
cp "$work/src/Lib.antt" "$work/whole"
notice "a file" '^parse0 : .* ≡ \[ (\w+)'
cp "$work/whole" "$work/src/Lib.antt"
notice "a run" '^run\d+ : travels .* (\w+) ≡ true$'
echo "A wrong number in a case is noticed."
