-- SPDX-License-Identifier: Apache-2.0
module

public import Arm64.State

/-! What an instruction may ask of the rest of the machine. As in `x86-model`, an instruction is a
tree of requests, so the same meaning can later run on a memory shared by several processors. -/

@[expose] public section
namespace Arm64

/-- What an access orders. The machine of `Machine` runs one processor, which cannot see it. -/
structure Order where
  acquire : Bool := false
  release : Bool := false
  /-- An acquire that may pass earlier releases, as LDAPR is. -/
  weak : Bool := false
  deriving DecidableEq, Repr

inductive Req
  | load (a : Addr) (bytes : Nat) (order : Order)
  | store (a : Addr) (bytes : Nat) (v : BitVec (8 * bytes)) (order : Order)
  /-- Replaces the old value by `f` of it in one indivisible step, and answers the old one. -/
  | modify (a : Addr) (bytes : Nat) (f : BitVec (8 * bytes) → BitVec (8 * bytes)) (order : Order)
  /-- DSB, DMB or ISB, with its fields -/
  | barrier (crm : BitVec 4) (op2 : BitVec 3)

abbrev Req.Ans : Req → Type
  | .load _ n _ | .modify _ n _ _ => BitVec (8 * n)
  | .store .. | .barrier .. => Unit

/-- How an instruction ends other than by going on to the next one. -/
inductive Exit
  /-- A call to the kernel. PC is still at the SVC. -/
  | svc (imm16 : BitVec 16)
  | brk (imm16 : BitVec 16)
  /-- The base was SP, which was not a multiple of 16. -/
  | spAlignment
  /-- An atomic or ordered access crossed a multiple of 16. -/
  | alignment (a : Addr)
  /-- The model makes no claim about what the processor does. -/
  | stuck
  deriving DecidableEq, Repr

inductive Prog (α : Type)
  | ret (a : α)
  | exit (x : Exit)
  | ask (q : Req) (k : q.Ans → Prog α)

namespace Prog
variable {α β : Type}

def bind : Prog α → (α → Prog β) → Prog β
  | .ret a, f => f a
  | .exit x, _ => .exit x
  | .ask q k, f => .ask q fun a => bind (k a) f

instance : Monad Prog where
  pure := .ret
  bind := bind

end Prog

/-- The meaning of an instruction. -/
abbrev Sem (α : Type) := StateT Regs Prog α

namespace Sem

def exit {α : Type} (x : Exit) : Sem α := fun _ => .exit x

def request (q : Req) : Sem q.Ans := fun s => .ask q fun a => .ret (a, s)

end Sem
end Arm64
