# arm64-model

A formal model of arm64 (AArch64) user code in Lean, for proofs about the machine code of arm64 binaries. It is a first counterpart of [`../x86-model`](../x86-model/README.md) and covers much less.

| Path | Contents |
|---|---|
| `lean/Arm64` | The model: registers and memory, decoder, encoder, the meaning of each instruction, a machine that runs them |
| `lean/Arm64/Proofs` | Theorems about the decoder and memory, and tools for proofs about code |
| `lean/Example`, `example` | A C function, and the proof that the code clang makes of it is correct |
| `lean/Check.lean`, `test` | The tests against a processor |

## What it says

`Machine.step` fetches the word at PC, decodes it and runs it. It gives the next state, or the reason why there is none: a system call, a breakpoint, a fault, or something that the model leaves out. An instruction is a tree of requests to memory (`Prog`), as in `x86-model`, so that a memory shared by several processors can be put under the same instructions later.

**Covered:** the integer instructions of Armv8.0, and pairs, literals, prefetches and all addressing modes of loads and stores, for general and vector registers. Also LDAR, STLR, LDAPR, LDAPUR and STLUR, the atomic instructions of LSE but CASP, the minimum, maximum and bit counts of CSSC, barriers, and the moves, copies and logic of vectors.

**Left out:**

- Floating-point and vector arithmetic, CRC32, cryptography, pointer authentication, exclusive loads and stores (LDXR, STXR), SVE and SME. `decode` gives `none` for these.
- Other processors and threads. The machine runs one by itself. Loads and stores carry their ordering, but nothing gives it a meaning yet.
- The kernel. A system call ends the run. There is no process, loader, signal or page table, and Mach-O files are not read. A proof is about code that lies in memory.
- Addresses with a nonzero top byte, where the model is stuck.
- What a data abort leaves behind in memory and in the registers of the load. Processors may have done a part of the instruction.
- Code that changes, timing, caches and speculation.

## What is proved

All proofs use only Lean's standard axioms. `lean/Example/Check.lean` fails the build otherwise.

| Theorem | Says |
|---|---|
| `encode_decode` | The word of the instruction that `w` decodes to is `w` |
| `decode_injective` | No two words decode to the same instruction |
| `Memory.read_write_same`, `Memory.read_write_apart` | A read gives what was just written there, and does not see writes elsewhere |
| `Example.sum_correct` | The eight instructions that Apple clang 21 makes of `example/sum.c` return the sum of any array to the caller, write no memory, and change only registers that a call may change |

It is not proved that `decode` finds every instruction that `encode` can write.

## What is tested

That processors do what the model says is tested, not proved. `test/run.sh` makes random instructions with random registers and memory, runs each on the Mac, and compares every register but X18 (which macOS keeps), the flags, PC and 256 bytes of memory with the model. Faults are compared too. SVC and BRK are not run.

The tests ran on one chip, an Apple M5 Pro under macOS, in user mode, one instruction at a time. Other processors may differ where the manual lets them. The first runs found one mistake in the model, now fixed: a prefetch from a misaligned SP does not fault.

`arm64-check cover` counts how many words of a file of code the model decodes. In the 245,221 words of the Rattle test program for arm64 (`../rattle/bootstrap/apple`), 319 were not modelled, nearly all of them floating-point or vector arithmetic.

## Use

Lean comes from [elan](https://github.com/leanprover/elan).

```
cd lean && lake build    # checks all proofs
../test/run.sh           # 800,000 random cases on an arm64 Mac
../test/example.sh       # compiles the example again and compares its code with the proof
```

To prove a function, copy its words from `xcrun llvm-objdump -d` and follow `lean/Example/Sum.lean`: `step_code` finds the instruction at PC, and `run_instr` works out what it does.

## Not connected to Rattle yet

Rattle's compiler proves its binaries in AnTT against `../x86-model`. This model is in Lean only, and nothing in Rattle uses it.
