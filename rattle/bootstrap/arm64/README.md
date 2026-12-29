# A proved arm64 backend, begun

This compiles the small language under the [bootstrap backend](../backend), `RattleMini.Words`, and functions made of it, to arm64 machine words, and proves in AnTT that the words do what the language says. The processor is the model of [`arm64-model`](../../../arm64-model/README.md), and what a command means is the same definition that [the x86-64 proof](../proof) uses.

It is a first part. It can't compile a Rattle program yet: see below.

## What is proved

`correct`, in [`Theorem.antt`](src/Theorem.antt): if `compile` gives code for a command, and the machine is about to run that code with the frame's registers set and what the command may touch mapped, then the machine gets to the end of the code, and all of memory is then what the command means. The three registers for the frame are as before, and so are the code and the rights to each page.

`correct_whatever_x18` says the same if X18 changes after any instruction, which macOS may do.

`functions_correct`, in [`Theorem/Functions.antt`](src/Theorem/Functions.antt), is about functions that call each other: if `compile_program` gives code for a list of functions, and the machine has just been sent to the start of one, with its arguments in place and a stack, then one of two things happens. Either the function returns to where it was called from, with the result and all of memory as the program means, and X19 to X29 and SP as before. Or there is no room for some function's frame, and the machine is at a `BRK #1`. `functions_correct_whatever_x18` says the same if X18 changes at any time.

This asks for a proof that the program has a meaning, `Called` in [`Meaning.antt`](src/Meaning.antt): that it ends, that it reads and writes only what it may, and that no function changes the two words of its frame that say where to return. A program can't assume anything about where that is. [`Example.antt`](src/Example.antt) has such a proof for a function that calls itself.

The code of each word is also decoded again as it is made, and `compile` gives nothing if an instruction doesn't come back. So the proof doesn't trust the encoder.

## What it covers

| | Compiled | Left out: `compile` gives nothing |
|---|---|---|
| Words | numbers, addresses in the frame and of items, the thread's pointer, loads, all unary and binary operators, `choose`, `compare_bytes` | 128-bit division, and operands nested too deep |
| Commands | all: `skip`, `then`, `branch`, `store`, `store_long`, `copy`, `move_bytes`, `fill_bytes`, `spread` | |
| Statements | commands, one after another, `branch`, `block`, `loop`, `exit` from any block or loop around it, `call`, `return` | calls through a pointer, and results of more than one word |
| Functions | any number of parameters, each a word; they may call each other and themselves | a frame of 2^30 bytes or more, or whose size isn't a multiple of 16; a program of 2^23 instructions or more |

Operands can be nested 16 deep. `compare_bytes` needs six registers of these.

`call` stores the result, a word, at an address that is computed after the call.

Nothing here covers the rest of a compiler yet: translating Rattle itself, threads, atomic operations, floating point, system calls, or the executable file. For those, [`../apple`](../apple/README.md) goes through C and clang, without a proof.

`trailing_zeros` and `count_ones` use CTZ and CNT, which need FEAT_CSSC. An M5 Pro has it. `sysctl hw.optional.arm.FEAT_CSSC` tells whether a Mac does.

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

## Runs of bytes

`copy`, `move_bytes`, `fill_bytes` and `compare_bytes` go eight bytes at a time, and then one at a time for what remains. `move_bytes` goes down from the end if the bytes go to a place that begins among those they come from, and else up. `spread` goes one at a time if what it repeats is 2 to 7 bytes long. Nothing is unrolled or uses vectors, so short copies of a known size take more instructions than they need.

`runs_repeat`, in [`Proofs/Steps.antt`](src/Proofs/Steps.antt), is the rule for loops that all of these proofs use.

## Files

| File | What it has |
|---|---|
| `src/Code.antt` | The code of each word and command, as instructions of the model |
| `src/Functions.antt` | Statements and functions, and their code |
| `src/Meaning.antt` | What statements and functions mean |
| `src/Evaluate.antt` | Runs a program by its meaning, for the test, with a proof that it agrees with `Meaning.antt` |
| `src/Assembly.antt` | `compile` and `compile_program`: the instructions as machine words, each checked |
| `src/Theorem.antt`, `src/Theorem/` | What is proved |
| `src/Example.antt` | A function that calls itself, and a proof about it |
| `src/Proofs/` | The proof: numbers, memory, single instructions, operators, loops, words, commands, frames, calls |
| `mount.py` | Lays out the arm64 model in `../../build` so that it shares Rattle's copy of the x86 model's library |
| `test/all.sh` | Checks the proof without the cache, then runs the tests |
| `test/programs.py` | Compiles random commands, runs them on this Mac and compares all memory with what the commands mean |
| `test/functions.py` | Does this for random programs of up to three functions, with recursion, loops, up to twelve arguments and stacks that are too small, and compares the result and the data. One program has an answer that is worked out without AnTT |

The tests need an arm64 Mac with Apple's command line tools, and AnTT built in `../../../antt`.
