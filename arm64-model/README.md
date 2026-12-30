# arm64-model

A formal model of arm64 (AArch64) user code in Lean and in AnTT, for proofs about arm64 binaries: single functions, and whole Mach-O programs of macOS with one thread that use files and the arguments they are started with. It is a first counterpart of [`../x86-model`](../x86-model/README.md) and covers much less.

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

`Process.step` adds macOS: the system calls `write` and `exit`, and ten on files: `read`, `pread`, `pwrite`, `openat`, `close`, `lseek`, `fstat`, `fstatat`, `unlinkat` and `renameatx_np`. `parse` reads an executable, and `Started` is the state in which `main` begins, wherever the file is loaded. `Correct file post` says that however macOS loads the file and answers its calls, the program never faults or leaves the model, ends after a bounded number of steps, and `post` holds of what it was started with, its status and its events. Those are what it wrote and what else it asked of macOS, with the answers. BRK #1 ends a program with SIGTRAP (`trapped`), as compilers expect of it. A write may take any number of the bytes, fail, or end the process with SIGPIPE, in each case after some bytes are out.

The model knows nothing of what is in files. Each answer is one that macOS may give: any bytes from a read, up to as many as were asked for, any descriptor or position, or any error, also after a part of the bytes is there. So `Correct` holds whatever is in the files and whatever others do with them, and a program can't be proved to read back what it wrote. The events say what it was told, so a theorem can speak of the output for the bytes that were read.

`main` gets the number of its arguments, and the addresses of the tables of its arguments and variables, which are above the stack.

**Covered:** the integer instructions of Armv8.0, and pairs, literals, prefetches and all addressing modes of loads and stores, for general and vector registers. Also LDAR, STLR, LDAPR, LDAPUR and STLUR, the atomic instructions of LSE but CASP, the minimum, maximum and bit counts of CSSC, barriers, and the moves, copies, logic, bit counts and sums across lanes of vectors. Of floating point, the scalar instructions on numbers of 32 and 64 bits: arithmetic, fused multiply-add, square root, comparisons, FCSEL, rounding to whole numbers, and conversions between the two formats and to and from integers.

Floating point is as FPCR = 0 makes it, which is how macOS starts a program: results are rounded to nearest, ties to even, subnormal numbers are kept, and the NaN of an operand is passed on. The results are exact to the bit, NaNs included.

**Left out:**

- Arithmetic on vectors, floating-point numbers of 16 bits, conversions with fixed-point numbers, FPCR and FPSR (so the flags for inexact results and the like are not kept), CRC32, cryptography, pointer authentication, exclusive loads and stores (LDXR, STXR), SVE and SME. `decode` gives `none` for these.
- Other processors and threads, in `Correct`. It is about one thread. Threads are in `MacOS/Threads`: they take turns, one instruction at a time, and `CorrectThreads` asks for a proof that no two of them race with plain loads and stores. The rules for such proofs are only in the AnTT version (`MacOS/Share`, `Own`, `Cells`, `Views` and `Atomics`), and the [backend for Rattle](../rattle/bootstrap/arm64/README.md#programs-with-threads) uses them for a whole program. That ordered instructions behave so on a processor is assumed. Fetching instructions does not count as a race.
- All other system calls, so also listing folders, clocks, sockets, and allocating and mapping memory. So too a call with an address that the program may not use in that way, or with a size that macOS refuses. A path is what comes before the first zero, of at most 1024 bytes with it.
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
- `main` starts with SP a multiple of 16 and 64 KiB of stack below it. The arguments and variables are above it, in memory that is the program's own to read and write.

## What is tested

That processors do what the model says is tested, not proved. `test/run.sh` makes random instructions with random registers and memory, runs each on the Mac, and compares every register but X18 (which macOS keeps), the flags, PC and 256 bytes of memory with the model. Faults are compared too. SVC and BRK are not run. Half of the floating-point operands are special numbers, close to each other, or such that the result is a tie or cancels. 2,000,000 cases of floating point alone had no difference.

The tests ran on one chip, an Apple M5 Pro under macOS, in user mode, one instruction at a time. Other processors may differ where the manual lets them. The first runs found one mistake in the model, now fixed: a prefetch from a misaligned SP does not fault.

`test/syscalls.c` calls `write` with random registers, on files, full and broken pipes and bad descriptors. In 600,000 calls only X0, X1 and X18 changed. (The model lets the flags N, Z and V change too.) It also makes 300,000 random calls of the other ten, of which two thirds fail, and compares each answer and the memory with what the model lets happen.

`test/litmus.c` looks for outcomes on the Mac that threads which take turns cannot have, for STLR, SWPAL, LDADDAL and CASAL with LDAR: in 5,120,000 tries each of three tests there were none. Plain loads and stores, for which the manual allows them, had them in all three tests.

`test/programs.sh` runs `example/hello.c`, `example/numbers.c`, which uses the stack, data and recursion, and `example/trap.c`, which ends at a BRK #1, on the Mac and on the model, at five levels of optimization. Output and status were the same. `example/files.c` uses all of the calls, its arguments and its variables. For that, `test/kernel.c` runs the program on the model and has macOS answer the calls.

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
.lake/build/bin/arm64-run --steps EXECUTABLE     # runs a file on the model, with no files open but its output
```

To prove a function, copy its words from `xcrun llvm-objdump -d` and follow `lean/Example/Sum.lean`: `step_code` finds the instruction at PC, and `run_instr` works out what it does. For a whole program, write its file with `test/embed.py`, and follow `lean/Example/Hello.lean`: `correct_of_safe` asks for `Safe`, which `Safe.at`, `Safe.write` and `Safe.exit` take apart. `test/embed.py` with `--antt` writes the file for AnTT, where `antt/Arm64/Example` has the same two proofs.

## What uses it in Rattle

[The start of a proved arm64 backend](../rattle/bootstrap/arm64/README.md) is based on the AnTT version. It compiles the small language under Rattle's bootstrap backend, except for 128-bit division, functions made of it that call each other, and whole macOS programs of these that compute with floating-point numbers, use files and their arguments, and exit, each with `Correct` proved of its executable. Programs that start threads and wait for each other can be proved too, as `CorrectThreads`. A translation that isn't proved lets it compile Rattle programs, also those with threads.

Rattle's compiler still makes x86-64 programs, and proves them in AnTT against `../x86-model`. [The path to arm64 for Rattle programs](../rattle/bootstrap/apple/README.md) goes through C and clang and proves nothing.
