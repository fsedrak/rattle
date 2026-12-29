#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Runs whole programs on this Mac and on the model, and compares output and status. Then tries files
# that the model must refuse. The stack protector is off because it is in libSystem.
set -euo pipefail
cd "$(dirname "$0")/../lean"
[[ $(uname -sm) == "Darwin arm64" ]] || { echo "This test needs an arm64 Mac."; exit 2; }
lake build arm64-run
run=$PWD/.lake/build/bin/arm64-run
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for name in hello numbers trap; do
  for level in 0 1 2 3 s; do
    file=$work/$name-O$level
    clang "-O$level" -fno-stack-protector -Wall -o "$file" "../example/$name.c"
    status=0; { "$file" > "$work/out" 2> "$work/err" 17>&-; } 2> /dev/null || status=$?
    model=0; "$run" "$file" > "$work/model-out" 2> "$work/model-err" || model=$?
    if cmp "$work/out" "$work/model-out" && cmp "$work/err" "$work/model-err" &&
      [[ $status == "$model" ]]
    then echo "$name -O$level: same output, status $status"
    else echo "$name -O$level: DIFFERS (status $status, model $model)"; cat "$work/model-err"; exit 1
    fi
  done
done

# Files, arguments and variables, where macOS answers the model's calls too
clang -O1 -Wall -o "$work/kernel" ../test/kernel.c
printf 'some text\n%2000s\n' end > "$work/text"
for level in 0 1 2 3 s; do
  # clang would call libSystem's strlen.
  clang "-O$level" -fno-stack-protector -fno-builtin -Wall -o "$work/files" ../example/files.c
  given=(./files text nowhere . "" text)
  (
    cd "$work"
    status=0; echo "from the input" | env -i ONE=1 TWO= "${given[@]}" > out 2> err || status=$?
    model=0; echo "from the input" | env -i ONE=1 TWO= ./kernel "$run" "${given[@]}" > model-out 2> model-err || model=$?
    if cmp out model-out && cmp err model-err && [[ $status == "$model" && $status == 46 ]]
    then echo "files -O$level: same output, status $status"
    else echo "files -O$level: DIFFERS (status $status, model $model)"; cat model-err; exit 1
    fi
  )
done

refuse() {
  status=0; "$run" "$1" > "$work/out" 2>&1 || status=$?
  [[ $status == 65 ]] || { echo "$2 was not refused"; exit 1; }
  echo "refused: $2"
}
cat > "$work/pointer.c" <<'C'
static int x; int *p = &x;
int main(void) { return *p; }
C
cat > "$work/print.c" <<'C'
#include <stdio.h>
int main(void) { puts("x"); }
C
cat > "$work/start.c" <<'C'
__attribute__((constructor)) static void start(void) {}
int main(void) { return 0; }
C
for name in pointer print start; do clang -o "$work/$name" "$work/$name.c"; done
refuse "$work/pointer" "a file with a pointer for dyld to fix up"
refuse "$work/print" "a file that calls libSystem"
refuse "$work/start" "a file with an initializer"
refuse /bin/ls "a universal file"
head -c 5000 "$work/hello-Os" > "$work/short"
refuse "$work/short" "a file cut short"
