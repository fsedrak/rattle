#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Builds a program and signs it: build.py MODULE NAME FILE, such as build.py Example.Hello hello hello.

NAME is a `Program` in the module RattleArm64.MODULE. AnTT gives the headers, the code and the data, and this puts them
where `file` in src/Program.antt says. It then adds an ad-hoc signature, without which macOS runs nothing. The proof is
about files with any signature, so it doesn't depend on this one."""
import hashlib
import os
import re
import struct
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
antt = here / "../../../antt/target/release/antt"
NAME = b"program\0"
BLOCK = 4096  # how many bytes each hash is of


def numbers(text, names, folder=here):
    """The lists of numbers that `names` are in a module with this text. It is in that folder's library for this run only."""
    path, lib = folder / "src/Random.antt", folder / "src/Lib.antt"
    old = lib.read_text()
    try:
        path.write_text(text)
        lib.write_text(old + "pub mod Random\n")
        out = []
        for name in names:
            got = subprocess.run([antt, "nf", "src/Random.antt", name], cwd=folder, capture_output=True, text=True)
            if got.returncode:
                why = subprocess.run([antt, "check", "src/Random.antt"], cwd=folder, capture_output=True, text=True)
                raise SystemExit((why.stdout + why.stderr)[:3000] + got.stdout[:2000] + got.stderr[:2000])
            out.append([int(n) for n in re.findall(r"\d+", got.stdout)])
        return out
    finally:
        path.unlink(missing_ok=True)
        lib.write_text(old)


def signature(contents, text_size, size):
    """An ad-hoc signature: a code directory with the SHA-256 of each block."""
    blocks = [contents[i:i + BLOCK] for i in range(0, len(contents), BLOCK)]
    first = 88 + len(NAME)
    directory = struct.pack(
        ">IIIIIIIIIBBBBIIIIQQQQ", 0xFADE0C02, first + 32 * len(blocks), 0x20400, 0x20002, first, 88, 0, len(blocks),
        len(contents), 32, 2, 0, 12, 0, 0, 0, 0, 0, 0, text_size, 1)
    directory += NAME + b"".join(hashlib.sha256(b).digest() for b in blocks)
    whole = struct.pack(">IIIII", 0xFADE0CC0, 20 + len(directory), 1, 0, 20) + directory
    assert len(whole) <= size, "The signature is longer than the headers say."
    return whole.ljust(size, b"\0")


def executable(pieces):
    """The file, from what `pieces` in src/Program.antt gives. None if the program doesn't link."""
    links, text_size, start, size, headers, words = pieces[:6]
    if not links:
        return None
    rest = pieces[6:]
    header, code, data = rest[:headers], rest[headers:headers + words], rest[headers + words:]
    text = bytes(header).ljust(BLOCK, b"\0") + struct.pack(f"<{words}I", *code)
    contents = (text.ljust(text_size, b"\0") + bytes(data)).ljust(start, b"\0")
    assert len(contents) == start, "A part is longer than the program says."
    return contents + signature(contents, text_size, size)


def main():
    if len(sys.argv) != 4:
        raise SystemExit(__doc__)
    module, name, path = sys.argv[1:]
    text = (f"from Prim.Native.Nat use ℕ\nfrom RattleArm64.{module} use {name}\nfrom RattleArm64.Program use pieces\n"
            f"from std.List use List\n\nall : List ℕ\nall = pieces {name}\n")
    made = executable(numbers(text, ["all"])[0])
    if made is None:
        raise SystemExit(f"{name} does not compile.")
    # macOS remembers the signature of a file that it has run, so this is a new one each time.
    Path(path).unlink(missing_ok=True)
    Path(path).write_bytes(made)
    os.chmod(path, 0o755)


if __name__ == "__main__":
    main()
