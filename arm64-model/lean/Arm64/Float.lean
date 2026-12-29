-- SPDX-License-Identifier: Apache-2.0
module

/-! Arithmetic on the bits of floating-point numbers, as IEEE 754 and the Arm manual define it. This is
what a processor does while FPCR is zero, as macOS starts a program: it rounds to nearest, keeps
subnormal numbers, and passes on the NaN of an operand. -/

@[expose] public section
namespace Arm64

/-- Single and double precision. -/
inductive Format where
  | single | double
  deriving DecidableEq, Repr

namespace Format

def bits : Format → Nat
  | single => 32
  | double => 64

/-- How many binary digits a number has, with the leading one, which its bits leave out. -/
def digits : Format → Nat
  | single => 24
  | double => 53

/-- The smallest number is 2 ^ -low, and all others are multiples of it. -/
def low : Format → Nat
  | single => 149
  | double => 1074

/-- The weight of the exponent's field. -/
def hidden (f : Format) : Nat := 2 ^ (f.digits - 1)

/-- The bits of infinity. -/
def infinity (f : Format) : Nat := 2 ^ (f.bits - 1) - f.hidden

/-- The weight of the sign. -/
def sign (f : Format) : Nat := 2 ^ (f.bits - 1)

/-- The bit that makes a NaN quiet. -/
def quiet (f : Format) : Nat := f.hidden / 2

/-- The NaN of an operation that has no result. -/
def noNumber (f : Format) : Nat := f.infinity + f.quiet

end Format

namespace Fp

def negative (f : Format) (a : Nat) : Bool := f.sign ≤ a

/-- Without the sign. -/
def size (f : Format) (a : Nat) : Nat := a % f.sign

def isNaN (f : Format) (a : Nat) : Bool := f.infinity < size f a

def isInfinite (f : Format) (a : Nat) : Bool := size f a = f.infinity

def isZero (f : Format) (a : Nat) : Bool := size f a = 0

def withSign (f : Format) (negative : Bool) (a : Nat) : Nat := if negative then f.sign + a else a

def negate (f : Format) (a : Nat) : Nat := withSign f (!negative f a) (size f a)

/-- A finite number without its sign, as a multiple of the smallest one. -/
def units (f : Format) (a : Nat) : Nat :=
  let exponent := size f a / f.hidden
  let fraction := size f a % f.hidden
  if exponent = 0 then fraction else (f.hidden + fraction) * 2 ^ (exponent - 1)

/-- `num / den` as a whole number, with ties to even. -/
def nearest (num den : Nat) : Nat :=
  let q := num / den
  match compare (2 * (num % den)) den with
  | .lt => q
  | .eq => q + q % 2
  | .gt => q + 1

/-- The number of binary digits. -/
def length (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

/-- The bits of the number nearest to `num / den`, which counts the smallest number. If the last digit
that a number of this size has is worth 2 ^ k, then k is also what its exponent's field adds. -/
def round (f : Format) (negative : Bool) (num den : Nat) : Nat :=
  let k := length (num / den) - f.digits
  withSign f negative (min (k * f.hidden + nearest num (den * 2 ^ k)) f.infinity)

/-! ## NaNs -/

def isSignaling (f : Format) (a : Nat) : Bool := isNaN f a && a / f.quiet % 2 = 0

def quieten (f : Format) (a : Nat) : Nat := if isSignaling f a then a + f.quiet else a

/-- What an operation gives if one of its operands is a NaN: the first signaling one, or else the first
one. A signaling one becomes quiet. -/
def anyNaN (f : Format) (operands : List Nat) : Option Nat :=
  match operands.find? (isSignaling f) with
  | some a => some (quieten f a)
  | none => operands.find? (isNaN f)

/-! ## Arithmetic -/

/-- `±x + ±y`, over `den`. Zero is negative only if both are. -/
def sum (f : Format) (s : Bool) (x : Nat) (t : Bool) (y den : Nat) : Nat :=
  if s = t then round f s (x + y) den
  else if x < y then round f t (y - x) den
  else round f (s && y < x) (x - y) den

def add (f : Format) (a b : Nat) : Nat :=
  if let some r := anyNaN f [a, b] then r
  else if isInfinite f a then
    if isInfinite f b && negative f a != negative f b then f.noNumber else a
  else if isInfinite f b then b
  else sum f (negative f a) (units f a) (negative f b) (units f b) 1

def sub (f : Format) (a b : Nat) : Nat :=
  if let some r := anyNaN f [a, b] then r else add f a (negate f b)

def mul (f : Format) (a b : Nat) : Nat :=
  let s := negative f a != negative f b
  if let some r := anyNaN f [a, b] then r
  else if isInfinite f a || isInfinite f b then
    if isZero f a || isZero f b then f.noNumber else withSign f s f.infinity
  else round f s (units f a * units f b) (2 ^ f.low)

def div (f : Format) (a b : Nat) : Nat :=
  let s := negative f a != negative f b
  if let some r := anyNaN f [a, b] then r
  else if isInfinite f a then if isInfinite f b then f.noNumber else withSign f s f.infinity
  else if isInfinite f b then withSign f s 0
  else if isZero f b then if isZero f a then f.noNumber else withSign f s f.infinity
  else round f s (units f a * 2 ^ f.low) (units f b)

/-- FMADD: `a + b * c`, rounded once. -/
def mulAdd (f : Format) (a b c : Nat) : Nat :=
  let s := negative f b != negative f c
  let none := isInfinite f b && isZero f c || isZero f b && isInfinite f c
  if let some r := anyNaN f [a, b, c] then
    if none && isNaN f a && !isSignaling f a then f.noNumber else r
  else if none then f.noNumber
  else if isInfinite f b || isInfinite f c then
    if isInfinite f a && negative f a != s then f.noNumber else withSign f s f.infinity
  else if isInfinite f a then a
  else sum f (negative f a) (units f a * 2 ^ f.low) s (units f b * units f c) (2 ^ f.low)

/-- The whole part of the square root of an `n` below 4 ^ k. -/
def rootBelow : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    let r := 2 * rootBelow k (n / 4)
    if (r + 1) * (r + 1) ≤ n then r + 1 else r

/-- The root is cut off at the smallest number. An odd number of halves says that something was. -/
def sqrt (f : Format) (a : Nat) : Nat :=
  if let some r := anyNaN f [a] then r
  else if isZero f a then a
  else if negative f a then f.noNumber
  else if isInfinite f a then a
  else
    let n := units f a * 2 ^ f.low
    let r := rootBelow (length n) n
    round f false (2 * r + if r * r = n then 0 else 1) 2

/-! ## Comparisons -/

/-- Whether `a < b`, neither being a NaN. -/
def less (f : Format) (a b : Nat) : Bool :=
  match negative f a, negative f b with
  | false, false => size f a < size f b
  | false, true => false
  | true, false => 0 < size f a + size f b
  | true, true => size f b < size f a

def equal (f : Format) (a b : Nat) : Bool := a = b || isZero f a && isZero f b

/-- FMIN and FMAX. -0 is below 0. -/
def least (f : Format) (a b : Nat) : Nat :=
  if let some r := anyNaN f [a, b] then r
  else if isZero f a && isZero f b then max a b
  else if less f a b then a else b

def greatest (f : Format) (a b : Nat) : Nat :=
  if let some r := anyNaN f [a, b] then r
  else if isZero f a && isZero f b then min a b
  else if less f a b then b else a

/-- FMINNM and FMAXNM, where a number is preferred to a quiet NaN. -/
def preferNumber (f : Format) (choose : Nat → Nat → Nat) (a b : Nat) : Nat :=
  let quiet (x : Nat) : Bool := isNaN f x && !isSignaling f x
  if quiet a && !quiet b then choose b b
  else if quiet b && !quiet a then choose a a
  else choose a b

/-! ## Whole numbers and conversions -/

inductive Rounding where
  | tiesEven | up | down | towardZero | tiesAway

/-- `num / den` as a whole number, where the number that is rounded may be negative. -/
def whole (way : Rounding) (negative : Bool) (num den : Nat) : Nat :=
  let ceiling := (num + den - 1) / den
  match way with
  | .tiesEven => nearest num den
  | .up => if negative then num / den else ceiling
  | .down => if negative then ceiling else num / den
  | .towardZero => num / den
  | .tiesAway => (2 * num + den) / (2 * den)

/-- FRINT -/
def toWhole (f : Format) (way : Rounding) (a : Nat) : Nat :=
  if let some r := anyNaN f [a] then r
  else if isInfinite f a then a
  else round f (negative f a) (whole way (negative f a) (units f a) (2 ^ f.low) * 2 ^ f.low) 1

/-- FCVT -/
def convert (f to : Format) (a : Nat) : Nat :=
  let s := negative f a
  if isNaN f a then
    withSign to s (to.infinity + quieten f a % f.hidden * to.hidden / f.hidden)
  else if isInfinite f a then withSign to s to.infinity
  else round to s (units f a * 2 ^ to.low) (2 ^ f.low)

/-- SCVTF and UCVTF of `±n` -/
def ofInt (f : Format) (negative : Bool) (n : Nat) : Nat := round f negative (n * 2 ^ f.low) 1

/-- FCVTxS and FCVTxU, to `n` bits. A number out of range gives the nearest one, and a NaN gives 0. -/
def toInt (f : Format) (way : Rounding) (signed : Bool) (n a : Nat) : BitVec n :=
  let s := negative f a
  let most := if signed then 2 ^ (n - 1) - (if s then 0 else 1) else if s then 0 else 2 ^ n - 1
  if isNaN f a then 0
  else
    let size := if isInfinite f a then most else min (whole way s (units f a) (2 ^ f.low)) most
    if s then -(.ofNat n size) else .ofNat n size

/-- The number that FMOV has as an immediate. -/
def immediate (f : Format) (imm : BitVec 8) : Nat :=
  let b := imm.getLsbD 6
  let wide := f.bits - f.digits
  let exponent := (if b then 2 ^ (wide - 1) - 4 else 2 ^ (wide - 1)) + (imm.extractLsb' 4 2).toNat
  withSign f (imm.getLsbD 7)
    (exponent * f.hidden + (imm.extractLsb' 0 4).toNat * (f.hidden / 16))

end Fp
end Arm64
