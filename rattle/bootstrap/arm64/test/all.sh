#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Checks the proof, then runs compiled commands, functions and whole programs on this Mac. usage: all.sh [SEED [COUNT]]
set -euo pipefail
cd "$(dirname "$0")/.."
antt=$PWD/../../../antt/target/release/antt
[[ -x $antt ]] || { echo "Build AnTT first: cargo build --release in antt/."; exit 2; }
[[ -d ../../build/mounts ]] || python3 ../apple/mounts.py
python3 mount.py
"$antt" fmt --check $(find src front/src -name '*.antt')
log=$(mktemp)
trap 'rm -f "$log"' EXIT
"$antt" check --no-cache src > "$log" 2>&1 || { cat "$log"; exit 1; }
tail -1 "$log"
(cd front && "$antt" check src) > "$log" 2>&1 || { cat "$log"; exit 1; }
tail -1 "$log"
python3 test/programs.py "${1:-1}" "${2:-100}"
python3 test/functions.py "${1:-1}" "${2:-100}"
python3 test/executables.py "${1:-1}" "${2:-100}"
python3 test/floats.py "${1:-1}" 200000
python3 test/files.py "${1:-1}" "${2:-100}"
python3 test/threads.py
if [[ -d ../../build/arm64-tests/steps ]]; then
  python3 test/rattle.py
else
  echo "Not run: test/rattle.py, which compiles Rattle programs. It takes an hour the first time."
fi
