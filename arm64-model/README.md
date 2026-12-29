# arm64-model

A formal model of arm64 (AArch64) user code in Lean and in AnTT, for proofs about arm64 binaries: single functions, and whole Mach-O programs of macOS that only write and exit. It is a first counterpart of [`../x86-model`](../x86-model/README.md) and covers much less.

| Path | Contents |
|---|---|
| `lean/Arm64` | The model: registers and memory, decoder, encoder, the meaning of each instruction, a machine that runs them |
| `lean/Arm64/MacOS` | Mach-O files, a process with one thread, its system calls, and rules for proofs about it |
| `lean/Arm64/Proofs` | Theorems about the decoder and memory, and tools for proofs about code |
| `lean/Example`, `example` | A C function and a whole C program, and the proofs that what clang makes of them is correct |
| [`antt`](antt/README.md) | The same model and theorems in AnTT |
| `lean/Run.lean` | `arm64-run`, which runs an executable on the model |
| `lean/Check.lean`, `test` | The tests against a processor and macOS |

## What it says

`Machine.step` fetches the word at PC, decodes it and runs it. It gives the next state, or the reason why there is none: a system call, a breakpoint, a fault, or something that the model leaves out. An instruction is a tree of requests to memory (`Prog`), as in `x86-model`, so that a memory shared by several processors can be put under the same instructions later.

`Process.step` adds macOS: the system calls `write` and `exit`. `parse` reads an executable, and `Started` is the state in which `main` begins, wherever the file is loaded. `Correct file post` says that however macOS loads the file and answers its calls, the program never faults or leaves the model, ends after a bounded number of steps, and `post` holds of its status and output. BRK #1 ends a program with SIGTRAP (`trapped`), as compilers expect of it. A write may take any number of the bytes, fail, or end the process with SIGPIPE, in each case after some bytes are out.

**Covered:** the integer instructions of Armv8.0, and pairs, literals, prefetches and all addressing modes of loads and stores, for general and vector registers. Also LDAR, STLR, LDAPR, LDAPUR and STLUR, the atomic instructions of LSE but CASP, the minimum, maximum and bit counts of CSSC, barriers, and the moves, copies, logic, bit counts and sums across lanes of vectors. Of floating point, the scalar instructions on numbers of 32 and 64 bits: arithmetic, fused multiply-add, square root, comparisons, FCSEL, rounding to whole numbers, and conversions between the two formats and to and from integers.

Floating point is as FPCR = 0 makes it, which is how macOS starts a program: results are rounded to nearest, ties to even, subnormal numbers are kept, and the NaN of an operand is passed on. The results are exact to the bit, NaNs included.

**Left out:**

- Arithmetic on vectors, floating-point numbers of 16 bits, conversions with fixed-point numbers, FPCR and FPSR (so the flags for inexact results and the like are not kept), CRC32, cryptography, pointer authentication, exclusive loads and stores (LDXR, STXR), SVE and SME. `decode` gives `none` for these.
- Other processors and threads. The machine runs one by itself. Loads and stores carry their ordering, but nothing gives it a meaning yet.
- All system calls but `write` and `exit`, so also reading, allocating and mapping memory.
- Files for which dyld has more to do than map them: `parse` refuses pointers to fix up, calls into libraries, initializers, thread-local variables, universal files and arm64e. `clang -fno-stack-protector` avoids the most common call into libSystem.
- Signals, but for the SIGPIPE of a write and the SIGTRAP of BRK #1. The model stops at any other breakpoint.
- Addresses with a nonzero top byte, where the model is stuck.
- What a data abort leaves behind in memory and in the registers of the load. Processors may have done a part of the instruction.
- Code that changes, timing, caches and speculation.

## What is proved

Everything in this table is proved in both versions. The Lean proofs use only Lean's standard axioms (`lean/Example/Check.lean` fails the build otherwise), and the AnTT proofs use none.

| Theorem | Says |
|---|---|
| `encode_decode` | The word of the instruction that `w` decodes to is `w` |
| `decode_injective` | No two words decode to the same instruction |
| `Memory.read_write_same`, `Memory.read_write_apart` | A read gives what was just written there, and does not see writes elsewhere |
| `Example.hello_correct` | `Correct` holds of the 16,872 bytes of the executable that clang makes of `example/hello.c`: it prints its text and exits with 0, or exits with 1 or is killed after printing a beginning of it, within 426 steps |
| `launch_started`, `Example.hello_starts` | The assumptions of `Correct` can be met |
| `Example.sum_correct` | The eight instructions that Apple clang 21 makes of `example/sum.c` return the sum of any array to the caller, write no memory, and change only registers that a call may change |

It is not proved that `decode` finds every instruction that `encode` can write.

## What is assumed of macOS

- Apple promises no stable system calls. The numbers and registers are those of macOS 27.2.
- dyld and libSystem run before `main`, and leave the image as the file has it. Nothing else changes the memory or registers of the process, as a debugger or an inserted library would.
- Nothing but its own calls ends the process. SIGKILL can end it at any time, and it has then written what it had written.
- FPCR is zero when `main` starts.
- `main` starts with SP a multiple of 16 and 64 KiB of stack below it.

## What is tested

That processors do what the model says is tested, not proved. `test/run.sh` makes random instructions with random registers and memory, runs each on the Mac, and compares every register but X18 (which macOS keeps), the flags, PC and 256 bytes of memory with the model. Faults are compared too. SVC and BRK are not run. Half of the floating-point operands are special numbers, close to each other, or such that the result is a tie or cancels. 2,000,000 cases of floating point alone had no difference.

The tests ran on one chip, an Apple M5 Pro under macOS, in user mode, one instruction at a time. Other processors may differ where the manual lets them. The first runs found one mistake in the model, now fixed: a prefetch from a misaligned SP does not fault.

`test/syscalls.c` calls `write` with random registers, on files, full and broken pipes and bad descriptors. In 600,000 calls only X0, X1 and X18 changed. (The model lets the flags N, Z and V change too.)

`test/programs.sh` runs `example/hello.c`, `example/numbers.c`, which uses the stack, data and recursion, and `example/trap.c`, which ends at a BRK #1, on the Mac and on the model, at five levels of optimization. Output and status were the same.

`arm64-check cover` counts how many words of a file of code the model decodes. In the 250,896 words of the Rattle test program for arm64 (`../rattle/bootstrap/apple`), 156 were not modelled, nearly all of them vector instructions: arithmetic, comparisons, and changes of the size or order of lanes.

`test/antt.sh` compares the two versions of the model, on random instructions and on whole files. [`antt/README.md`](antt/README.md#agreement-with-the-lean-version) says how. The other tests here run the Lean version.

## Use

Lean comes from [elan](https://github.com/leanprover/elan). AnTT is built with `cargo build --release` in [`../antt`](../antt/README.md).

```
test/all.sh                                      # all of the below, on an arm64 Mac
cd lean && lake build                            # checks all proofs, and builds the tools
../test/run.sh                                   # 800,000 random cases
../test/example.sh                               # compiles the proved examples again and compares
../test/antt.sh                                  # the AnTT proofs, and that both versions agree
../test/programs.sh                              # whole programs, on the Mac and on the model
.lake/build/bin/arm64-run --steps EXECUTABLE     # runs a file on the model
```

To prove a function, copy its words from `xcrun llvm-objdump -d` and follow `lean/Example/Sum.lean`: `step_code` finds the instruction at PC, and `run_instr` works out what it does. For a whole program, write its file with `test/embed.py`, and follow `lean/Example/Hello.lean`: `correct_of_safe` asks for `Safe`, which `Safe.at`, `Safe.write` and `Safe.exit` take apart. `test/embed.py` with `--antt` writes the file for AnTT, where `antt/Arm64/Example` has the same two proofs.

## What uses it in Rattle

[The start of a proved arm64 backend](../rattle/bootstrap/arm64/README.md) is based on the AnTT version. It compiles the small language under Rattle's bootstrap backend, except for 128-bit division, functions made of it that call each other, and whole macOS programs of these that compute with floating-point numbers, write and exit, each with `Correct` proved of its executable. A translation that isn't proved lets it compile Rattle programs that use no threads or files.

Rattle's compiler still makes x86-64 programs, and proves them in AnTT against `../x86-model`. [The path to arm64 for Rattle programs](../rattle/bootstrap/apple/README.md) goes through C and clang and proves nothing.
