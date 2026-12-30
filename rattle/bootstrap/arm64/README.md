# A proved arm64 backend, begun

This compiles the small language under the [bootstrap backend](../backend), `RattleMini.Words`, and functions made of it, to arm64 machine words, and proves in AnTT that the words do what the language says. It also makes whole executables for macOS that use files and their arguments, and proves them from the first instruction to the last. The processor is the model of [`arm64-model`](../../../arm64-model/README.md), and what a command means is the same definition that [the x86-64 proof](../proof) uses.

[`compile.py`](#rattle-programs) compiles Rattle programs with it. **What a Rattle program means is not carried over by a proof**: the step from Rattle's MIR to this language is only tested. The proof starts after it.

## What is proved

`correct`, in [`Theorem.antt`](src/Theorem.antt): if `compile` gives code for a command, and the machine is about to run that code with the frame's registers set and what the command may touch mapped, then the machine gets to the end of the code, and all of memory is then what the command means. The three registers for the frame are as before, and so are the code and the rights to each page.

`correct_whatever_x18` says the same if X18 changes after any instruction, which macOS may do.

`functions_correct`, in [`Theorem/Functions.antt`](src/Theorem/Functions.antt), is about functions that call each other: if `compile_program` gives code for a list of functions, and the machine has just been sent to the start of one, with its arguments in place and a stack, then one of two things happens. Either the function returns to where it was called from, with the result and all of memory as the program means, and X19 to X29 and SP as before. Or there is no room for some function's frame, and the machine is at a `BRK #1`. `functions_correct_whatever_x18` says the same if X18 changes at any time.

This asks for a proof that the program has a meaning, `Called` in [`Meaning.antt`](src/Meaning.antt): that it ends, that it reads and writes only what it may, and that no function changes the two words of its frame that say where to return. A program can't assume anything about where that is. [`Example.antt`](src/Example.antt) has such a proof for a function that calls itself.

`programs_correct`, in [`Theorem/Programs.antt`](src/Theorem/Programs.antt), is about whole programs. If `links` holds of a program, and the program has a meaning wherever macOS puts it (`Means`), then `Correct` of [the model](../../../arm64-model/README.md#what-it-says) holds of its executable, byte for byte: however macOS loads the file and answers its calls, the program never faults, it ends, and how it ends, what it has written and what else it has asked of macOS are as the meaning says, for the arguments and variables that it was started with. It exits with the low byte of its first function's result, or earlier at `quit`, or SIGPIPE kills it at a write, or SIGTRAP does when there is no stack left for a frame. The meaning has to say something of all of these. A program that may run forever has no meaning here.

[`Example/Hello.antt`](src/Example/Hello.antt) uses it: `hello` prints its text and exits with 0, or exits with 1 or is killed after printing a beginning of it, and never runs out of stack. `echo`, in [`Example/Echo.antt`](src/Example/Echo.antt), reads up to 16 bytes, prints them, and exits early with the number of its arguments. What is proved of it holds whatever is there to read: that it prints a beginning of just the bytes that `read` gave it.

Floating-point numbers are passed around as their bits. `result`, in [`Floats.antt`](src/Floats.antt), says what each operation gives, to the last bit. [`Proofs/Ieee.antt`](src/Proofs/Ieee.antt) proves that these are the numbers of Rattle's language: each result is the one that Rattle's definition of IEEE 754 gives, and where that is a NaN, it is some NaN. Rattle leaves open which.

The code of each word is also decoded again as it is made, and `compile` gives nothing if an instruction doesn't come back. So the proof doesn't trust the encoder.

## What it covers

| | Compiled | Left out: `compile` gives nothing |
|---|---|---|
| Words | numbers, addresses in the frame and of items, the thread's pointer, loads, all unary and binary operators, `choose`, `compare_bytes` | 128-bit division, and operands nested too deep |
| Commands | all: `skip`, `then`, `branch`, `store`, `store_long`, `copy`, `move_bytes`, `fill_bytes`, `spread` | |
| Statements | commands, one after another, `branch`, `block`, `loop`, `exit` from any block or loop around it, `call`, `return`, `write`, `ask` for ten more system calls on files, `quit`, `compute`, `share`, `wait`, `wake`, `start` | calls through a pointer, results of more than one word, and all other system calls |
| Floating point (`compute`) | `+`, `-`, `*`, `/`, the least and the greatest, comparisons, fused multiply-add, square root, rounding to a whole number in five ways, conversions between 32 and 64 bits and to and from 64-bit integers | vectors, numbers of 16 bits |
| Atomic operations (`share`) | load, store, swap, add, and compare and exchange, of 1, 2, 4 or 8 bytes, each in one order that all threads see (LDAR, STLR, SWPAL, LDADDAL, CASAL) | weaker orders, which get this one |
| Threads | `start` with a function, an argument and a stack in the program's own memory; `wait` until a word of 4 bytes changes, for a time or for ever; `wake` one or all | waiting for a thread to end, using its stack again, and thread-local variables |
| Functions | any number of parameters, each a word; they may call each other and themselves | a frame of 2^30 bytes or more, or whose size isn't a multiple of 16; a program of 2^23 instructions or more |
| Programs | functions, and up to 2^30 bytes of data, with an address for each static. The first function may have up to three parameters: the number of arguments, and the addresses of the tables of arguments and variables | anything from a library |

Operands can be nested 16 deep. `compare_bytes` needs six registers of these.

`call` stores the result, a word, at an address that is computed after the call. `write` does the same with macOS's answer: how many bytes it took, which may be less than all, or 2^64 less the error number. `ask` is the same for the calls of [the model](../../../arm64-model/README.md#what-it-says): `read`, `pread`, `pwrite`, `openat`, `close`, `lseek`, `fstat`, `fstatat`, `unlinkat` and `renameatx_np`. A program has a meaning only if it is right for every answer that macOS may give, as the model says nothing of what is in files. `quit` ends the program from inside any function.

What a program may touch may depend on what has happened so far, for threads that hand memory to each other. `write` and `ask` never change it, and `share` and `start` may. In a program with one thread it is always the data, the stack and what the program is started with.

What `share` finds, and what it means for the thread's own memory, is up to the `cells` of a `World`. There are two kinds:

- `alone`, for programs with one thread: it finds what memory holds. `wait`, `wake` and `start` have no meaning there, and a loop must end.
- `cells_of`, in [`Rules.antt`](src/Rules.antt), for one thread of several: it finds anything that the program's rules allow, and must keep to them. A loop may go on for ever, as one that waits for another thread might.

## Programs with threads

Whoever writes such a program says by `Rules` what its threads agree on. Each thread keeps a log of what it did that matters to the others: what it had macOS do, what it found and left in a cell, and which threads it started. The rules say

- what a thread may read and write, from its log alone. So a thread that sets a flag can give away memory by that, and the one that finds the flag set can take it
- which places are cells, which all threads use, only by `share` and `wait`
- what always holds of all logs, of what macOS was asked for, and of memory
- with what a new thread may start.

`Laws` is what must be proved of them: no thread may write what another may use, nobody has a right to a cell, a thread always has its stack, and so on. Then each function that a thread starts with is proved as if it were alone, with `share` finding whatever the rules allow.

`threads_correct`, in [`Theorem/Threads.antt`](src/Theorem/Threads.antt), makes one statement of these about the executable: `CorrectThreads` of [the model](../../../arm64-model/antt/Arm64/MacOS/Threads.antt). Whichever thread takes the next step, each time, no two threads ever race, no thread does anything that the model has no meaning for, and if the program ends, its status and what it has written are as they should be. It doesn't say that the program ends, so a proof doesn't rule out that threads wait for each other for ever.

[`Example/Handoff.antt`](src/Example/Handoff.antt) has this for a whole program. Its first thread starts a second one and waits for a flag. The second writes a text, sets the flag, and wakes the first, which prints the text.

`start` asks macOS for the thread by a Mach message, `thread_create_running`, `wait` and `wake` are the calls `ulock_wait` and `ulock_wake`, and no library is used. When the function of a thread returns, the thread sleeps until the program ends, so its stack can't be used again. macOS also keeps one more port name for each thread that was started.

Other system calls aren't covered. For those, [`../apple`](../apple/README.md) goes through C and clang, without a proof.

`trailing_zeros` and `count_ones` use CTZ and CNT, which need FEAT_CSSC. An M5 Pro has it. `sysctl hw.optional.arm.FEAT_CSSC` tells whether a Mac does.

## Rattle programs

```
./rattle-arm64 hello.rt --run
```

This makes the executable `hello` of one program and runs it. The program may use `std` and have more modules beside it, and its `main` may give nothing, a `u8`, an `ExitCode` or a `Result<(), _>`. The first time takes about an hour, for the standard library, and after that a program takes one or two minutes. If the front end refuses a function, this says which one and why, but not on which line.

`compile.py` does the same for any list of crates:

```
./compile.py --unproved CRATES OUTPUT
```

`CRATES` lists crates as for [`../apple/stage0.py`](../apple/README.md), and the front end is the same: the [reference](../../reference), evaluated by AnTT. It takes about an hour the first time, and keeps what it has in `WORK`. The rest takes seconds for a small program and about a minute for one that uses the standard library.

| Step | Where | Proved |
|---|---|---|
| Rattle to MIR | `../../reference` | no |
| MIR to a program of the language above | [`front/`](front/src) | no, tested |
| the program to headers, code and data | `src/` | yes, `programs_correct`, for a program that has a meaning |
| a faster way to compute the same | [`src/Quick.antt`](src/Quick.antt) | yes, `quick_pieces_same` |
| the signature, and writing the file | `build.py` | no |

`programs_correct` asks for a proof that the program has a meaning, `Means`. There is none for a compiled Rattle program, so the theorem isn't applied to any yet. What the proof gives here is that the backend has no mistake of its own for every program that has one.

`front/` finds which functions and data a program needs, numbers them, and adds some functions of its own:

- **Calls through a pointer.** A pointer to a function is its number. A function for each count of arguments finds the number in a search tree of direct calls. A number that isn't there traps.
- **Results of more than one word.** The caller passes the address for the result as one more argument.
- **Pages.** The program has 512 MiB of its own memory for them, which macOS gives it as it is used. Only the last pages taken can be given back. One thread at a time takes or returns pages, under a lock.
- **Divisions of 128 bits.** A function subtracts and shifts.
- **Floating point that the processor has no instruction for.** Functions work on the bits, for the remainder of a division, and to go to and from integers of 128 bits.
- **Atomic operations** are `share`, in the one order that all threads see, whatever order the source asks for. So a fence is nothing.
- **Threads.** A thread's stack comes from the pages, 2 MiB if the program doesn't say, so there is room for about 240 at once. When its function returns, the thread waits to be given another one, as only then can its stack be used again. If there is no room, or macOS refuses, the library gets an error.
- **Thread-local variables** are in a block of zeros that each thread has, at the end of its stack. The block is cleared before the thread gets another function.
- **Waiting.** A wait with a limit is rounded up to microseconds, and ends after 71 minutes at the latest. The library then waits again. Waking some but not all of several waiting threads wakes all.
- **Pointers in data.** The start of the program stores them.
- **Files.** The library asks what x86-64 Linux would answer, so [`Files.antt`](front/src/Files.antt) translates flags, folders, what is known of a file, and errors, as [`runtime.c`](../apple/runtime/runtime.c) does in C.
- **Arguments and variables.** The start of the program copies them to where the library looks for them.
- **`main`** runs in a thread of its own with 8 MiB of stack, as the proof is only sure of 64 KiB in the first thread. That one waits until the program ends.
- **Operators** on integers that have no result end the program with a message and SIGTRAP: one that overflows, a division by zero, or a shift by the width or more. [`Overflow.antt`](../apple/backend/src/Overflow.antt), which the C backend shares, adds the tests for that. MIR leaves open what happens then.
- **Panics** end the program with SIGTRAP, as does a stack that is full.

A program that reaches something left out also ends with SIGTRAP: vectors of floating-point numbers, and listing a folder. `compile.py` lists the functions that have such a statement, by number. A write to a pipe that nobody reads ends the program with SIGPIPE, where on Linux it is an error.

All 145 programs that `test/rattle.py` tries pass, 14 of them with threads or atomic operations. One is compared with Python on some 28,000 results of operators on integers, near the limits of all twelve types. Two more of the library's tests with threads aren't tried, as the reference refuses them: it has no `nanosleep`, so a program can't sleep.

## How the code uses registers

A word that is `d` operands deep is computed in X`d`, so words need no memory for their operands. Commands use X0 to X6. X16 holds a quotient for a moment. X26 to X29 hold the lowest address that the stack may use, the address of the executable, the thread's pointer and the frame's pointer. A function uses X8 to X12 as it starts, and X30 and SP as usual. X18 isn't used, and nothing changes X19 to X28.

## Frames and calls

The first eight arguments are in X0 to X7, and the others are at SP, eight bytes each. The result is in X0. This is what C does with words, but C knows nothing of X26 to X28.

| Address | What is there |
|---|---|
| X29 + 16 + 8k | argument 8 + k, which the caller left at the end of its own frame |
| X29 + 8 | where to return to |
| X29 | the caller's X29 |
| X29 − 8(i + 1) | argument i, of the first eight, stored as the function starts |
| below that | what the function wants, down to SP, which is X29 less the size of the frame |

[`Proofs/Arguments.antt`](src/Proofs/Arguments.antt) proves that a function finds each argument there. A function traps before it stores anything if its frame would go below X26.

## Executables

```
./build.py Example.Hello hello hello    # makes the executable `hello` of `hello` in src/Example/Hello.antt
```

| In the file | In memory, from the first byte | What |
|---|---|---|
| 0 | 0 | The headers |
| 4096 | 4096 | The functions, then the start of the program, 7 instructions, and then 8 where a thread stays when its function has returned |
| the next page | 2^25 | The data that doesn't start as zeros |
| after that | | The signature |

The data is always as far from the code, so the code of a function doesn't depend on how much code there is. The program starts by finding out where it is, takes 64 KiB of the stack that macOS gives it as its limit, calls the first function, and exits with the result.

macOS runs only signed files. `file`, in [`Program.antt`](src/Program.antt), leaves room for the signature, and the theorem holds whatever bytes are there. `build.py` makes an ad-hoc signature, which needs no certificate. It isn't proved, and neither is `build.py`, which puts together what `pieces` says. The test compares some bytes of each file with `file`.

`Correct` is about the model's macOS. [What that assumes](../../../arm64-model/README.md#what-is-assumed-of-macos) holds here too.

## Runs of bytes

`copy`, `move_bytes`, `fill_bytes` and `compare_bytes` go eight bytes at a time, and then one at a time for what remains. `move_bytes` goes down from the end if the bytes go to a place that begins among those they come from, and else up. `spread` goes one at a time if what it repeats is 2 to 7 bytes long. Nothing is unrolled or uses vectors, so short copies of a known size take more instructions than they need.

`runs_repeat`, in [`Proofs/Steps.antt`](src/Proofs/Steps.antt), is the rule for loops that all of these proofs use.

## Files

| File | What it has |
|---|---|
| `src/Code.antt` | The code of each word and command, as instructions of the model |
| `src/Functions.antt` | Statements and functions, and their code |
| `src/Floats.antt` | Operations on floating-point numbers, their code and what they give |
| `src/Atomics.antt` | Atomic operations, their code and what they give |
| `src/Launch.antt` | The code that starts a thread, and where one stays at its end |
| `src/Meaning.antt` | What statements and functions mean |
| `src/Rules.antt` | What the threads of a program agree on, and what `share` and `start` mean then |
| `src/Program.antt` | Whole programs, and their executables |
| `src/Evaluate.antt` | Runs a program by its meaning, for the test, with a proof that it agrees with `Meaning.antt` |
| `src/Assembly.antt` | `compile` and `compile_program`: the instructions as machine words, each checked |
| `src/Quick.antt` | Computes what `Program.antt` says without making any code twice, with a proof that it is the same |
| `src/Theorem.antt`, `src/Theorem/` | What is proved |
| `src/Example.antt`, `src/Example/` | A function that calls itself, a program that prints a line, one that prints what it reads, and one with two threads, with proofs about them |
| `src/Proofs/` | The proof: numbers, memory, single instructions, operators, loops, words, commands, frames, calls, system calls, floating point, atomic operations, starting threads and waiting, what the other threads may do meanwhile, and what is where in the file and in memory |
| `src/Unfold.antt` | The definitions that `refl` needs to see that a program links |
| `build.py` | Makes an executable of a program, and signs it |
| `rattle-arm64` | Compiles one Rattle program |
| `compile.py` | Compiles Rattle crates |
| `front/src/Lower.antt` | A function of MIR as statements. `Draft.antt` has these, which still name functions and data, and `Shorten.antt` changes commands to what the backend takes |
| `front/src/Floats.antt` | MIR's operations on floating-point numbers |
| `front/src/Runtime.antt`, `front/src/Files.antt`, `front/src/FloatRoutines.antt` | The functions that every program gets |
| `front/src/Link.antt` | Numbers functions, places data, and checks the numbers that `compile.py` gives |
| `front/src/Emit.antt` | Tells `compile.py` what each function needs |
| `mount.py` | Lays out the arm64 model in `../../build` so that it shares Rattle's copy of the x86 model's library |
| `test/all.sh` | Checks the proof without the cache, then runs the tests. It runs `test/rattle.py` only if its front end has been built |
| `test/programs.py` | Compiles random commands, runs them on this Mac and compares all memory with what the commands mean |
| `test/functions.py` | Does this for random programs of up to three functions, with recursion, loops, atomic operations, up to twelve arguments and stacks that are too small, and compares the result and the data. One program has an answer that is worked out without AnTT |
| `test/executables.py` | Makes executables of random programs that also read, write, open files, look at their arguments and variables, and exit anywhere, and compares output and status with what they mean, on macOS and for some also on the Lean version of the model. It closes files, breaks a pipe, and fills the stack to its last byte and beyond |
| `test/floats.py` | Compiles each of MIR's operations on floating-point numbers, 96 with both formats and all integer types, and compares it with what clang makes of the same in C, on 200,000 operands each |
| `test/files.py` | Makes random calls on files with `front/src/Files.antt` and with `../apple/runtime/runtime.c`, and compares the answers, the errors and the files after |
| `test/threads.py` | Runs the program with two threads, and one whose nine threads count in one place, 500 times each |
| `test/rattle.py` | Compiles the 145 test programs of `../apple/tests.py` and compares output and status with what each should have. Takes about five minutes once the front end is done |

The programs that run out of stack in the tests leave reports in macOS's Console. The tests need an arm64 Mac with Apple's command line tools, and AnTT built in `../../../antt`.
