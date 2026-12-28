# A proved arm64 backend, begun

This compiles the small language under the [bootstrap backend](../backend), `RattleMini.Words`, to arm64 machine words, and proves in AnTT that the words do what the language says. The processor is the model of [`arm64-model`](../../../arm64-model/README.md), and what a command means is the same definition that [the x86-64 proof](../proof) uses.

It is a first part. It can't compile a Rattle program yet: see below.

## What is proved

`correct`, in [`Theorem.antt`](src/Theorem.antt): if `compile` gives code for a command, and the machine is about to run that code with the frame's registers set and what the command may touch mapped, then the machine gets to the end of the code, and all of memory is then what the command means. The three registers for the frame are as before, and so are the code and the rights to each page.

`correct_whatever_x18` says the same if X18 changes after any instruction, which macOS may do.

The code of each word is also decoded again as it is made, and `compile` gives nothing if an instruction doesn't come back. So the proof doesn't trust the encoder.

## What it covers

| | Compiled | Left out: `compile` gives nothing |
|---|---|---|
| Words | numbers, addresses in the frame and of items, the thread's pointer, loads, all unary and binary operators, `choose`, `compare_bytes` | 128-bit division, and operands nested too deep |
| Commands | all: `skip`, `then`, `branch`, `store`, `store_long`, `copy`, `move_bytes`, `fill_bytes`, `spread` | |

Operands can be nested 16 deep. `compare_bytes` needs six registers of these.

Nothing here covers the rest of a compiler yet: functions, calls, stack frames, threads, atomic operations, floating point, system calls, or the executable file. For those, [`../apple`](../apple/README.md) goes through C and clang, without a proof.

`trailing_zeros` and `count_ones` use CTZ and CNT, which need FEAT_CSSC. An M5 Pro has it. `sysctl hw.optional.arm.FEAT_CSSC` tells whether a Mac does.

## How the code uses registers

A word that is `d` operands deep is computed in X`d`, so words need no memory for their operands. Commands use X0 to X6. X16 holds a quotient for a moment. X27, X28 and X29 hold the address of the executable, the thread's pointer and the frame's pointer. X18 isn't used.

## Runs of bytes

`copy`, `move_bytes`, `fill_bytes` and `compare_bytes` go eight bytes at a time, and then one at a time for what remains. `move_bytes` goes down from the end if the bytes go to a place that begins among those they come from, and else up. `spread` goes one at a time if what it repeats is 2 to 7 bytes long. Nothing is unrolled or uses vectors, so short copies of a known size take more instructions than they need.

`runs_repeat`, in [`Proofs/Steps.antt`](src/Proofs/Steps.antt), is the rule for loops that all of these proofs use.

## Files

| File | What it has |
|---|---|
| `src/Code.antt` | The code of each word and command, as instructions of the model |
| `src/Assembly.antt` | `compile`: the instructions as machine words, each checked |
| `src/Theorem.antt` | What is proved |
| `src/Proofs/` | The proof: numbers, memory, single instructions, operators, loops, words, commands |
| `mount.py` | Lays out the arm64 model in `../../build` so that it shares Rattle's copy of the x86 model's library |
| `test/all.sh` | Checks the proof without the cache, then runs the test |
| `test/programs.py` | Compiles random commands, runs them on this Mac and compares all memory with what the commands mean |

The test needs an arm64 Mac with Apple's command line tools, and AnTT built in `../../../antt`.
