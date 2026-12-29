# The AnTT version

[AnTT](../../antt/README.md) is the proof assistant that Rattle's own proofs are written in. This is the model of `../lean`, and its proofs, in AnTT. It takes numbers, bit vectors and lists from [`../../x86-model/x86/antt`](../../x86-model/x86/antt/README.md), whose README also says how Lean's logic and names carry over.

```
../test/antt.sh                                  # all proofs, then the comparison with Lean
../../antt/target/release/antt check Arm64       # the proofs only; --no-cache checks everything again
```

The second command needs the link `x86-model/antt.lib` to `antt/lib`, which `antt.sh` makes. AnTT refuses holes, and axioms that the project file does not list; it lists none. AnTT trusts its native arithmetic on numerals.

| Module | Contents |
|---|---|
| `State`, `Bitmask`, `Prog`, `Instr`, `Encode`, `Decode`, `Float`, `Exec`, `Machine`, `MacOS/MachO`, `MacOS/Calls`, `MacOS/Process` | The model, each as the Lean file of its name |
| `Proofs/Decode`, `Proofs/Memory` | `encode_decode`, `decode_injective`, `read_write_same`, `read_write_apart` |
| `Proofs/Run`, `MacOS/Safe` | One lemma for each kind of instruction in the examples, and the rules for a process |
| `MacOS/Launch`, `Example/Check` | The assumptions can be met |
| `Example/Sum`, `Example/Hello` | `sum_correct` and `hello_correct` |
| `Compare`, `MacOS/Compare` | The half of `../test/antt.sh` that AnTT evaluates |
| `Unfold`, `Example/HelloFile` | Made by `../test/unfold.py` and `../test/embed.py` |

## Differences from the Lean version

- Floating-point numbers are those of [Rattle's own definition](../../rattle/logic/semantics/ieee) of IEEE 754, `RattleIeee`. `Float` adds what a processor does with their bits and with NaNs. The Lean version has a definition of its own, so the comparison below also tests Rattle's.
- X and V registers are functions of the register number, not vectors of 32, and `Result` stands for `Except Stop`.
- Lean evaluates an instruction of a proof with the tactic `run_instr`. Here `Proofs/Run` has a lemma for each kind (`run_movz`, `run_add`, ...), and `unfolding Arm64.Unfold.all` lets `refl` do the rest. A proof about code with other instructions needs more such lemmas.
- `Safe-at`, `Safe-write` and `Safe-exit` take all their arguments in the open.
- Lean's `∃` is a pair, so `hello_correct` contains a function that finds a step for each state it can reach.

## Agreement with the Lean version

No theorem says that a definition here means the same as its Lean twin, so `../test/antt.sh` compares them. The Lean version writes small theorems with its results in them, and AnTT checks those on this version:

- random instructions with random registers and memory: the whole state after, or the reason for the stop;
- 40 random words for each of these, near the encodings that the model knows: which of them `decode` accepts;
- three executables, with each bit of their headers changed in turn: whether `parse` accepts the file, and the segments and entry it finds;
- runs of these executables from `launch`, and of `example/calls.c`, which makes each of the ten other calls with arguments and variables, with random answers from macOS: the events, status and registers.

The script then puts a wrong number in a few of these, which must fail. `Started`, `Runs`, `Correct` and the statements of the theorems were compared by reading only.
