#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compares how Linux's calls on files are answered here and in ../../apple: files.py SEED COUNT.

../front/src/Files.antt and ../../apple/runtime/runtime.c both answer them with macOS's. This makes COUNT programs of
random calls. Each is built with the functions of the first and in C with the second, and both run in folders with the
same files. Their answers, what they read and learn of files, and the files that they leave must be the same. It exits
with 1 if anything differs."""
import os
import random
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from build import executable, numbers  # noqa: E402

FRONT, RUNTIME = HERE.parent / "front", HERE.parent.parent / "apple/runtime"
MAIN = 40  # `caller_number 2`, after two that only a thread would use
STEPS, ROOM = 60, 256  # calls in a program, and bytes for what each gives
FOLDER = 2**32 - 100  # where the program runs
# Nothing changes these, so all that is known of them must be the same.
FIXED = ["../fixed/file", "../fixed/folder", "../fixed/link", "../fixed/folder/inner", "/dev/ttyp0"]
PATHS = ["a", "a", "b", "b", "folder", "folder/x", "link", "loop", "closed", "none/x", "a/x", "", "n" * 300, *FIXED]
FLAGS = [0x40, 0x40, 0x40, 0x80, 0x100, 0x200, 0x400, 0x800, 0x1000, 0x101000, 0x8000, 0x10000, 0x20000, 0x80000]
SENT = bytes(random.Random(0).randrange(256) for _ in range(ROOM))
# The routine's constructor, and the function in C
CALLS = {
    "read": ("read_file", "sys_read"), "write": ("write_file", "sys_write"), "read_at": ("read_at", "sys_pread64"),
    "write_at": ("write_at", "sys_pwrite64"), "open": ("open_file", "sys_openat"), "close": ("close_file", "sys_close"),
    "seek": ("seek", "sys_lseek"), "fstat": ("status_of", "sys_fstat"), "stat": ("status_at", "sys_newfstatat"),
    "statx": ("long_status", "sys_statx"), "rename": ("rename_file", "sys_renameat2"), "remove": ("remove_file", "sys_unlinkat"),
}


def steps(r):
    """Calls, whose arguments are numbers, or places: ("path", which), "sent" and "room" """
    path = lambda: ("path", r.randrange(len(PATHS) - len(FIXED)))
    any_path = lambda: ("path", r.randrange(len(PATHS)))
    file = lambda: r.choice((3, 3, 3, 4, 4, 5, 6, 9, 2**32 + 3, 2**32 - 1))
    folder = lambda: r.choice((FOLDER,) * 12 + (3, 77, 2**64 - 100))
    size = lambda: r.choice((0, 1, 8, r.randrange(100)))
    where = lambda: r.choice((0, 1, r.randrange(100), r.randrange(100), 2**64 - 1))
    opening = lambda: ("open", [folder(), path(), r.choice((0, 1, 2, 2, 2)) | sum({r.choice(FLAGS) for _ in range(r.randrange(4))})
                                | r.choice((0,) * 12 + (0x200000, 0x4000)), r.choice((0o644, 0o600, 0o700))])
    yield "open", [FOLDER, ("path", 0), 0x42, 0o644]
    yield "open", [FOLDER, ("path", len(PATHS) - len(FIXED)), 0, 0]
    for _ in range(STEPS - 2):
        kind = r.randrange(20)
        if kind < 4:
            yield opening()
        elif kind < 6:
            yield "read", r.choice(([file(), "room", size()], [0, "room", 2**31 + 7], [3, 8, 5]))
        elif kind < 9:
            yield "write", [file(), "sent", size()]
        elif kind < 10:
            yield "read_at", [file(), "room", size(), where()]
        elif kind < 11:
            yield "write_at", [file(), "sent", size(), where()]
        elif kind < 12 and r.random() < 0.5:
            yield "close", [file()]
        elif kind < 14 and kind > 11:
            yield "seek", [file(), r.choice((0, 1, 50, 2**64 - 3)), r.choice((0, 1, 2, 2, 3, 2**32))]
        elif kind < 15 and kind > 11:
            yield "fstat", [file(), "room"]
        elif kind < 16:
            yield "stat", [folder(), any_path(), "room", r.choice((0, 0x100, 0x1000))]
        elif kind < 17:
            yield "statx", [r.choice((folder(), folder(), 3)), any_path(), r.choice((0, 0x100, 0x1000)), 0xFFF, "room"]
        elif kind < 18:
            yield "rename", [folder(), path(), folder(), path(), r.choice((0, 0, 1, 2, 3))]
        else:
            yield "remove", [folder(), path(), r.choice((0, 0, 0x200))]


TEXTS = b"".join(p.encode() + b"\0" for p in PATHS)
OFFSETS = [len(b"".join(p.encode() + b"\0" for p in PATHS[:i])) for i in range(len(PATHS))]
RESULTS = STEPS * (8 + ROOM)
HEADER = f"""from Prim.Native.Nat use ℕ, ◌+◌
from Rattle.assembler.specs.Instructions use Bits64
from RattleArm64.Functions use Function, Statement
from RattleArm64.Program use Program, pieces
from RattleArm64Front.Draft use
    close_file, long_status, open_file, read_at, read_file, remove_file, rename_file, routine_number,
    seek, status_at, status_of, write_at, write_file
from RattleArm64Front.Runtime use pages_size, runtime
from RattleArm64Front.Short use give, nothing, ◌⨟◌
from RattleMini.Item use static_item
use RattleMini.Words as Words
from RattleMini.Words use Word, address_of, below, binary, number
from X86.Init use ◌#◌
from std.Bool use true
from std.List use List, [], map, ◌++◌, ◌∷◌
from std.Option use none

place : (static offset : ℕ) → Word
place static offset = binary Words.add (address_of (static_item static)) (number offset)

unused : Function
unused = record {{ parameters = 0; size = 0; body = give 0 }}

made : Function → Program
made main = record {{
  functions = runtime {MAIN} true nothing none 0 ++ [ unused, unused, main ];
  initial = map (λ n. n # 8) [ {', '.join(map(str, bytes(64) + SENT + TEXTS))} ];
  size = 32768 + pages_size;
  statics = [ 0, 32768, 24576, 64, {64 + ROOM}, 4096 ];
}}
"""


def in_antt(which, calls):
    lines = []
    for i, (name, given) in enumerate(calls):
        at = i * (8 + ROOM)
        words = [f"place 4 {OFFSETS[a[1]]}" if isinstance(a, tuple) else {"sent": "place 3 0", "room": f"place 5 {at + 8}"}.get(a) or f"number {a}"
                 for a in given]
        lines.append(f"Statement.call (routine_number {CALLS[name][0]}) [ {', '.join(words)} ] (place 5 {at})")
    lines += [f"Statement.call (routine_number write_file) [ number 1, place 5 0, number {RESULTS} ] (below 8)", "give 0"]
    parts, text = [lines[i:i + 10] for i in range(0, len(lines), 10)], ""
    for k, part in enumerate(parts):
        text += f"\npart{which}_{k} : Statement\npart{which}_{k} =\n    " + "\n    ⨟ ".join(part) + "\n"
    body = " ⨟ ".join(f"part{which}_{k}" for k in range(len(parts)))
    return text + (f"\npieces{which} : List ℕ\npieces{which} =\n"
                   f"    pieces (made (record {{ parameters = 0; size = 16; body = {body} }}))\n")


def in_c(which, calls):
    text = f"static void run{which}(void) {{\n"
    for i, (name, given) in enumerate(calls):
        at = i * (8 + ROOM)
        words = [f"(W)(texts + {OFFSETS[a[1]]})" if isinstance(a, tuple) else {"sent": "(W)sent", "room": f"(W)(results + {at + 8})"}.get(a) or f"{a}ull"
                 for a in given]
        text += f"  S64(results + {at}, {CALLS[name][1]}({', '.join(words)}));\n"
    return text + "}\n"


def files_for(folder):
    (folder / "folder").mkdir(parents=True)
    (folder / "b").write_bytes(b"What is in b")
    (folder / "folder/x").write_bytes(b"x")
    (folder / "link").symlink_to("b")
    (folder / "loop").symlink_to("loop")
    (folder / "closed").write_bytes(b"")
    (folder / "closed").chmod(0)


def left(folder):
    """The files of a folder, with what is in them"""
    found = {}
    for at in sorted(folder.rglob("*")):
        mode = at.lstat().st_mode
        what = os.readlink(at) if at.is_symlink() else None if at.is_dir() else at.stat().st_size if not mode & 0o400 else at.read_bytes()
        found[str(at.relative_to(folder))] = mode, what
    return found


def without_times(name, given, got):
    """What must be the same: not when a file that the program may change was made, or its number"""
    if name not in ("fstat", "stat", "statx") or name != "fstat" and PATHS[given[1][1]] in FIXED:
        return got
    own = [(40, 48), (72, 136)] if name == "statx" else [(16, 24), (80, 128)]
    for start, end in own:
        got = got[:start] + bytes(end - start) + got[end:]
    return got


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    r = random.Random(seed)
    programs = [list(steps(r)) for _ in range(count)]
    built = numbers(HEADER + "".join(in_antt(i, it) for i, it in enumerate(programs)), [f"pieces{i}" for i in range(count)], FRONT)
    problems, seen = [], Counter()
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder).resolve()
        kernel = (RUNTIME / "runtime.c").read_text()
        (folder / "main.c").write_text(
            kernel + f"static char results[{RESULTS}];\nstatic const char sent[] = {{ {', '.join(map(str, SENT))} }};\n"
            + f"static const char texts[] = {{ {', '.join(map(str, TEXTS))} }};\n"
            + "".join(in_c(i, it) for i, it in enumerate(programs))
            + "W rattle_main(void) {\n  switch (atoi(getenv(\"WHICH\"))) {\n"
            + "".join(f"  case {i}: run{i}(); break;\n" for i in range(count))
            + "  }\n  sys_write(1, (W)results, sizeof results);\n  return 0;\n}\n")
        subprocess.run(["clang", "-O1", "-w", "-I", RUNTIME, "-o", folder / "in_c", folder / "main.c"], check=True)
        (folder / "fixed/folder").mkdir(parents=True)
        (folder / "fixed/file").write_bytes(bytes(1234))
        (folder / "fixed/folder/inner").write_bytes(b"in here")
        (folder / "fixed/link").symlink_to("file")
        for path in folder.rglob("fixed/**/*"):
            if path.is_file() and not path.is_symlink():
                path.chmod(0o444)
        for i, calls in enumerate(programs):
            made = executable(built[i])
            if made is None:
                problems.append(f"{i}: it doesn't compile")
                continue
            path = folder / f"program{i}"
            path.write_bytes(made)
            path.chmod(0o755)
            got = {}
            for name, program in ("macOS", folder / "in_c"), ("compiled", path):
                files_for(folder / f"{name}{i}")
                done = subprocess.run([program], cwd=folder / f"{name}{i}", env={"WHICH": str(i)}, stdin=subprocess.DEVNULL, capture_output=True, timeout=60)
                got[name] = done.returncode, done.stdout, left(folder / f"{name}{i}")
            (status, wanted, files), (own_status, own, own_files) = got["macOS"], got["compiled"]
            if (status, len(wanted)) != (0, RESULTS) or (own_status, len(own)) != (0, RESULTS):
                problems.append(f"{i}: they end with {status} and {own_status}, and write {len(wanted)} and {len(own)} bytes")
                continue
            for k, (name, given) in enumerate(calls):
                at = k * (8 + ROOM)
                a, b = (without_times(name, given, it[at:at + 8 + ROOM]) for it in (wanted, own))
                answer = int.from_bytes(a[:8], "little", signed=True)
                seen[name, answer if answer < 0 else 0] += 1
                if a != b:
                    where = [n - 8 for n in range(8 + ROOM) if a[n] != b[n]]
                    problems.append(f"{i}: call {k}, {name} {given}: {answer} in C, {int.from_bytes(b[:8], 'little', signed=True)} here. Bytes {where} differ")
                    break
            else:
                if files != own_files:
                    problems.append(f"{i}: the files differ: {files} in C, {own_files} here")
    print(f"{count} programs of {STEPS} calls, {len(problems)} differ")
    for name in CALLS:
        errors = {-e: n for (it, e), n in sorted(seen.items(), reverse=True) if it == name and e}
        print(f"  {name}: {seen[name, 0]} succeed; errors: {', '.join(f'{e} ({n})' for e, n in errors.items()) or 'none'}")
    for it in problems[:5]:
        print(it[:1500])
    return bool(problems)


if __name__ == "__main__":
    sys.exit(main())
