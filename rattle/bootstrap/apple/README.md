# Rattle on Apple silicon

This compiles Rattle programs to native arm64 executables for macOS. The rest of Rattle makes x86-64 Linux ones.

It is a second end for [stage 0](../../reference/stage0/README.md), the compiler that AnTT runs. The front end is the reference's, and `backend/` replaces the last step of [the bootstrap backend](../BACKEND.md): it prints each function as C, which clang compiles.

```sh
(cd ../antt && cargo build --release --locked)   # AnTT, ten minutes
python3 bootstrap/apple/stage0.py --unproved crates ./app
```

`crates` has [the same lines](../../reference/stage0/README.md) as for `stage0.sh`, and so do the variables. A path in it may be quoted. You need macOS 14.4 or later on Apple silicon, Xcode's command line tools and rustup, but neither Homebrew nor a newer Bash.

The code is for the Mac that compiles it: `-mcpu=apple-m5` on an M5, for example. Set `CPU=apple-m1` for a program that has to run on every Mac with Apple silicon.

## What it is not

- **Nothing here is proved.** The theorem of `../proof` ends in x86 code. This path adds to what is trusted the printer in `backend/`, `stage0.py`, `runtime/` and clang. So `--unproved` is required.
- It doesn't run the `rattle` compiler, with its prover and its O3 backend, on a Mac. That compiler writes x86-64 ELF files.
- It checks no borrows or contracts, as stage 0 doesn't.
- A program sees x86-64 Linux: `std::env::consts` says so, and `runtime/runtime.c` translates the system calls.
- The reference knows only the few system calls that the compiler makes, which are for files. So a program can use files, the standard streams, its arguments and the heap, but no clock, socket or child process.
- Its other [known faults](../../reference/README.md#known-faults) are here too, but one: it leaves open what an operator that overflows does, and here that ends the program, as below.
- Inline assembly and vector intrinsics are x86's, so a function with them isn't compiled, and overflows if it is called.

A panic prints its message and ends the process with SIGTRAP. So does an operator on integers that has no result: one that overflows, a division by zero, or a shift by the width or more. [`backend/src/Overflow.antt`](backend/src/Overflow.antt) says when that is. It looks at the operators of both dialects, as MIR has the same for them. `wrapping_add` and the like wrap as they should. A plain cast isn't looked at. In the Rust dialect `as` keeps the low bits.

## How it works

| Part | |
|---|---|
| `mounts.py` | Writes `build/mounts`, as `../mounts/generate.sh` does |
| `stage0.py` | Runs AnTT and clang, step by step. `WORK` names the folder with their results. |
| `backend/` | The printer, in AnTT. It shares `../backend`'s layouts, frames and `Words`, a small language of loads, stores and arithmetic. |
| `runtime/rattle.h` | That small language in C, with atomics and floats |
| `runtime/runtime.c` | Pages, threads, waiting and system calls, over macOS's libSystem |
| `tests.py` | Runs `programs/`, the reference's test programs, `tests/first_programs` and `tests/library/threads`. Compares some 28,000 results of operators on integers with Python's |

Each local variable is an array of bytes, which clang moves to registers. A result that isn't a word goes where the last argument points. Every atomic is sequentially consistent, whatever order the source asks for, since x86's stores are stronger than ARM's.
