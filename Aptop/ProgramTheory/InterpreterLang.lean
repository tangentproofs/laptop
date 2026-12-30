import Aptop.ProgramTheory.InterpreterTime
import Aptop.ProgramTheory.InterpreterProb
import Aptop.ProgramTheory.InterpreterFast
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor

/-!
# The interpreter's language: names, values, and the book's operators

`Interpreter.Demo` gave the programming notations a first-order syntax over three
integer variables with fixed names. This module is the language the command line
now runs: any number of variables with any names, whose values are integers,
binaries and lists, and expressions with the operators of the book.

## The model

Programs are `Prog ℕ Value` — the core abstract syntax of `Interpreter`, so
`run`, `runAll`, `denote`, the timed interpreters and every soundness and
completeness theorem apply unchanged. A variable is a natural number; the parser
keeps a table from numbers to the names written in the source. Numbers rather
than strings are the variables because the kernel compares them instantly, which
keeps the demonstrations below proofs by reduction.

`Value` has the kinds `int`, `bool` and `list`, `rat` for an exact rational that is
not an integer, and `real` for a rounded number. "In program theory, an array
is a list variable, and array element assignment assigns the list variable to a
new list that is like the old list but differs in one item" (Section 5.1.0), so
there is no separate array type: `A i:= e` is *defined* as the book's rewriting
`A:= i→e | A` (`assignIdx`), and `denote_assignIdx_iff` proves that it is the
book's definition `A′i = e ∧ (∀j· j⧧i ⇒ A′j = A j) ∧ x′=x ∧ y′=y ∧ ...`. A
two-dimensional element assignment `A i j:= e` is `A:= (i; j)→e | A` in the same
way, a path into nested lists.

## Honest scope

The language is untyped: each operator is total, reading its operands at the
kind it expects (`Value.toInt`, `toBool`, `toList`), so `3 + ⊤` is `3` rather
than an error. Where the book leaves a value undefined — division by `0`, an
index outside a list — this language gives a fixed one (`0`, and no change for an
assignment outside the list), and `log x` is `0` when `x` is not positive. The book's types,
bunches, sets, strings and records are not here.

Rationals are exact: `1.5` and `1/3` are the book's numbers, and `+ – × /`, `^` and the
comparisons do not round. A logarithm may be irrational, so `log x` is a
single-precision number, and so is what is computed from one. On b4 every number that
is not an integer is a single-precision number, so the parser has a second reading
(`PS.float`), in which literals and `/` are; the b4 compiler and its checks use it.
-/

namespace Aptop.ProgramTheory.Interpreter.Lang

/-! ### Values -/

/-- A value: a number, a binary, or a list of values. -/
inductive Value where
  /-- An integer. -/
  | int (k : ℤ)
  /-- A binary. -/
  | bool (b : Bool)
  /-- A list. -/
  | list (vs : List Value)
  /-- A real, as an IEEE 754 single-precision number: the 32 bits of a `Float32`
  (`Float32.ofBits`). Keeping the bits, not the float, gives values a decidable
  equality and the compiler a definition to meet. -/
  | real (bits : UInt32)
  /-- An exact rational that is not an integer. The operators make one only with
  `Value.ofRat`, which gives an integer as `int`, so equal numbers are equal values. -/
  | rat (q : ℚ)
  deriving Repr

mutual

/-- Equality of values is decidable, by a reduction the kernel can carry out. -/
def Value.decEq : (a b : Value) → Decidable (a = b)
  | .int a, .int b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Value.int.inj e)
  | .bool a, .bool b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Value.bool.inj e)
  | .list as, .list bs =>
    match Value.decEqList as bs with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse fun e => h (Value.list.inj e)
  | .real a, .real b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Value.real.inj e)
  | .rat a, .rat b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Value.rat.inj e)
  | .int _, .bool _ | .int _, .list _ | .bool _, .int _ | .bool _, .list _
  | .list _, .int _ | .list _, .bool _ | .int _, .real _ | .bool _, .real _ | .list _, .real _
  | .real _, .int _ | .real _, .bool _ | .real _, .list _
  | .rat _, .int _ | .rat _, .bool _ | .rat _, .list _ | .rat _, .real _
  | .int _, .rat _ | .bool _, .rat _ | .list _, .rat _ | .real _, .rat _ =>
    isFalse Value.noConfusion

/-- Equality of lists of values is decidable. -/
def Value.decEqList : (as bs : List Value) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    match Value.decEq a b, Value.decEqList as bs with
    | isTrue h₁, isTrue h₂ => isTrue (h₁ ▸ h₂ ▸ rfl)
    | isFalse h₁, _ => isFalse fun e => h₁ (List.cons.inj e).1
    | _, isFalse h₂ => isFalse fun e => h₂ (List.cons.inj e).2
  | [], _ :: _ => isFalse fun e => nomatch e
  | _ :: _, [] => isFalse fun e => nomatch e

end

instance : DecidableEq Value := Value.decEq

/-- The value of a variable that was never assigned. -/
instance : Inhabited Value := ⟨.int 0⟩

/-! ### Reals

A number that is rounded, a logarithm or any real on b4, is kept as an IEEE 754
single-precision number, as b4's float instructions compute it (`B4.f32op`): each operation is `Float32`'s on the
numbers the bits stand for. -/

/-- `x + y` on the numbers the bits stand for. -/
def Real32.add (x y : UInt32) : UInt32 := (Float32.ofBits x + Float32.ofBits y).toBits
/-- `x – y`. -/
def Real32.sub (x y : UInt32) : UInt32 := (Float32.ofBits x - Float32.ofBits y).toBits
/-- `x × y`. -/
def Real32.mul (x y : UInt32) : UInt32 := (Float32.ofBits x * Float32.ofBits y).toBits
/-- `x / y`. -/
def Real32.div (x y : UInt32) : UInt32 := (Float32.ofBits x / Float32.ofBits y).toBits
/-- `x < y`. -/
def Real32.lt (x y : UInt32) : Bool := decide (Float32.ofBits x < Float32.ofBits y)
/-- `–x`: the sign bit flipped, IEEE 754's negation. -/
def Real32.neg (x : UInt32) : UInt32 := x ^^^ 0x80000000
/-- `x ^ n`, as `1 × x × ⋯ × x`. -/
def Real32.pow (x : UInt32) : ℕ → UInt32
  | 0 => (Float32.ofInt 1).toBits
  | n + 1 => Real32.mul (Real32.pow x n) x

/-- An integer as a real. -/
def Real32.ofInt (k : ℤ) : UInt32 := (Float32.ofInt k).toBits

/-- The size of the whole number that the bits below the sign stand for, or `none`
if it is not a whole number (or is infinite or NaN). It is read from the exponent
and the fraction, not with `Float32`, so the kernel can compute it. -/
def Real32.wholeMag (m : ℕ) : Option ℕ :=
  let e := m / 2 ^ 23
  let f := 2 ^ 23 + m % 2 ^ 23
  if m = 0 then some 0
  else if e = 0 ∨ e = 255 then none
  else if 150 ≤ e then some (f * 2 ^ (e - 150))
  else if f % 2 ^ (150 - e) = 0 then some (f / 2 ^ (150 - e))
  else none

/-- The integer a real is equal to, if it is a whole number. -/
def Real32.whole? (x : UInt32) : Option ℤ :=
  (Real32.wholeMag (x &&& 0x7FFFFFFF).toNat).map fun n =>
    if x &&& 0x80000000 = 0 then (n : ℤ) else -n

/-- `–x` is the whole number `–k` just when `x` is the whole number `k`. -/
theorem Real32.whole?_neg (x : UInt32) :
    Real32.whole? (Real32.neg x) = (Real32.whole? x).map (- ·) := by
  have hx : x &&& 0x80000000 = 0 ∨ x &&& 0x80000000 = 0x80000000 := by
    simp only [← UInt32.toBitVec_inj, UInt32.toBitVec_and]
    have := BitVec.and_twoPow x.toBitVec 31
    split at this
    · exact .inr this
    · exact .inl this
  have hd : ∀ a b c : UInt32, (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
    intro a b c
    simp only [← UInt32.toBitVec_inj, UInt32.toBitVec_and, UInt32.toBitVec_xor]
    ext i hi
    simp [Bool.and_xor_distrib_right]
  have hm : (x ^^^ 0x80000000) &&& 0x7FFFFFFF = x &&& 0x7FFFFFFF := by
    rw [hd, show (0x80000000 : UInt32) &&& 0x7FFFFFFF = 0 from rfl, UInt32.xor_zero]
  have hs : (x ^^^ 0x80000000) &&& 0x80000000 = (x &&& 0x80000000) ^^^ 0x80000000 := by
    rw [hd, UInt32.and_self]
  unfold Real32.whole? Real32.neg
  rw [hm, hs, Option.map_map]
  congr 1
  funext n
  rcases hx with h | h <;> simp [h]

/-- The number the bits stand for, as `m × 2^e` with whole `m` and `e`; nothing for
an infinity or a NaN. It reads the bits, so the kernel can compute it. -/
def Real32.parts (x : UInt32) : Option (ℤ × ℤ) :=
  let frac : ℕ := x.toNat % 2 ^ 23
  let ex : ℕ := x.toNat / 2 ^ 23 % 256
  let sign : ℤ := if x.toNat < 2 ^ 31 then 1 else -1
  if ex = 255 then none
  else if ex = 0 then some (sign * (frac : ℤ), -149)
  else some (sign * ((frac + 2 ^ 23 : ℕ) : ℤ), (ex : ℤ) - 150)

/-- `floor x`, the greatest integer that is at most `x`; `0` for an infinity or a NaN. -/
def Real32.floor (x : UInt32) : ℤ :=
  match Real32.parts x with
  | some (m, e) => if 0 ≤ e then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat
  | none => 0

/-- The number the bits stand for, exactly; nothing for an infinity or a NaN. -/
def Real32.toRat? (x : UInt32) : Option ℚ :=
  (Real32.parts x).map fun (m, e) =>
    if 0 ≤ e then ((m * 2 ^ e.toNat : ℤ) : ℚ) else mkRat m (2 ^ (-e).toNat)

/-- The leading 53 or 54 bits of a positive rational, as `(m, e)` for `m × 2^e`, and
whether that is less than `q`. As only bits after the leading 53 are cut, `m × 2^e`
has the same `floor (log q)`. -/
def Real32.leading (q : ℚ) : ℕ × ℤ × Bool :=
  let n := q.num.toNat
  let s : ℤ := 53 - ((Nat.log2 n : ℤ) - Nat.log2 q.den)
  let a := n * 2 ^ s.toNat
  let b := q.den * 2 ^ (-s).toNat
  (a / b, -s, a % b != 0)

/-- The single-precision number nearest to a rational; of two that are as near, the even
one. It is rounded once, on whole numbers: `|q|` is `n × 2^(e-1)`, where the last bit of
`n` says that bits were cut, so that a number is not mistaken for a tie. The bits that
`d` drops are those after the 24 that a real keeps, or after `2^-149`, the last bit of
the smallest reals. A `k` that rounds up to `2^24`, or to `2^23` for the smallest reals,
carries into the exponent, and past the greatest real the result is the infinity. -/
def Real32.ofRat (q : ℚ) : UInt32 :=
  if q = 0 then 0 else
  let (m, e, cut) := Real32.leading |q|
  let n : ℕ := 2 * m + (if cut then 1 else 0)
  let d : ℕ := max (Nat.log2 n - 23) (-148 - e).toNat
  let half : ℕ := 2 ^ (d - 1)
  let k : ℕ := n / 2 ^ d
  let r : ℕ := n % 2 ^ d
  let k : ℕ := if half < r ∨ (r = half ∧ k % 2 = 1) then k + 1 else k
  let x := UInt32.ofNat (min ((e + (d : ℤ) + 148).toNat * 2 ^ 23 + k) 0x7F800000)
  if q < 0 then Real32.neg x else x

/-- The real just below the integer `n`. -/
def Real32.below (n : ℤ) : UInt32 :=
  if 0 < n then Real32.ofInt n - 1 else if n < 0 then Real32.ofInt n + 1 else 0x80000001

/-- `log (m × 2^e)` for `0 < m`, the binary logarithm. Its floor is the whole number
`k = Nat.log2 m + e`. The rest is in `0,..1`, and is computed on `Float`. Rounding
to a real can reach `k + 1`, as for `log (2^24 - 1)`; the answer is then the real
just below, so that an integer is at most the answer just when it is at most the
true logarithm. -/
def Real32.log (m : ℕ) (e : ℤ) : UInt32 :=
  let k := Nat.log2 m
  -- the leading 53 bits, which is all a `Float` keeps
  let j := min k 52
  let lead := Float.ofNat (m >>> (k - j)) / Float.ofNat (2 ^ j)
  let r := (Float.ofInt (k + e) + lead.log2).toFloat32
  if r < Float32.ofInt (k + e + 1) then r.toBits else Real32.below (k + e + 1)

namespace Value

/-- Whether the value is a real. -/
def isReal : Value → Bool
  | .real _ => true
  | _ => false

@[simp] theorem isReal_int (k : ℤ) : (int k).isReal = false := rfl
@[simp] theorem isReal_bool (b : Bool) : (bool b).isReal = false := rfl
@[simp] theorem isReal_list (vs : List Value) : (list vs).isReal = false := rfl
@[simp] theorem isReal_real (x : UInt32) : (real x).isReal = true := rfl

/-- Whether the value is an exact rational that is not an integer. -/
def isRat : Value → Bool
  | .rat _ => true
  | _ => false

@[simp] theorem isRat_int (k : ℤ) : (int k).isRat = false := rfl
@[simp] theorem isRat_bool (b : Bool) : (bool b).isRat = false := rfl
@[simp] theorem isRat_list (vs : List Value) : (list vs).isRat = false := rfl
@[simp] theorem isRat_real (x : UInt32) : (real x).isRat = false := rfl
@[simp] theorem isRat_rat (q : ℚ) : (rat q).isRat = true := rfl
@[simp] theorem isReal_rat (q : ℚ) : (rat q).isReal = false := rfl

/-- A rational as a value: an integer when it is one. -/
def ofRat (q : ℚ) : Value := if q.den = 1 then .int q.num else .rat q

/-- The value read as an exact number, a real as the number its bits stand for; nothing
for an infinity or a NaN, and `0` for what is not a number. -/
def toRat? : Value → Option ℚ
  | .int k => some k
  | .rat q => some q
  | .real x => Real32.toRat? x
  | _ => some 0

/-- The value read as an exact number; `0` if it is not one. -/
def toRat (v : Value) : ℚ := v.toRat?.getD 0

@[simp] theorem toRat_int (k : ℤ) : (int k).toRat = k := rfl
@[simp] theorem toRat_rat (q : ℚ) : (rat q).toRat = q := rfl

@[simp] theorem isReal_ofRat (q : ℚ) : (ofRat q).isReal = false := by
  unfold ofRat; split <;> rfl

/-- `ofRat` keeps the number. -/
@[simp] theorem toRat_ofRat (q : ℚ) : (ofRat q).toRat = q := by
  unfold ofRat
  split
  · rename_i h; exact Rat.coe_int_num_of_den_eq_one h
  · rfl

/-- The value read as a real: an integer or a rational is converted; `0` if it is no
number. -/
def toReal : Value → UInt32
  | .real x => x
  | .rat q => Real32.ofRat q
  | .int k => Real32.ofInt k
  | _ => 0

/-- The value read as an integer; `0` if it is not one. -/
def toInt : Value → ℤ
  | .int k => k
  | _ => 0

/-- The value read as an integer, also when it is a real that is a whole number;
`0` if it is neither. -/
def wholeInt : Value → ℤ
  | .real x => (Real32.whole? x).getD 0
  | v => v.toInt

mutual

/-- The value with each real, also inside a list, written as the integer or the exact
rational it is: two values are `=` when these are the same, so `log 32 = 5` and
`log 8 / 2 = 1.5`. -/
def whole : Value → Value
  | .real x => match Real32.whole? x with
    | some k => .int k
    | none => match Real32.toRat? x with
      | some q => ofRat q
      | none => .real x
  | .rat q => ofRat q
  | .list vs => .list (wholes vs)
  | .int k => .int k
  | .bool b => .bool b

/-- `whole` of each item. -/
def wholes : List Value → List Value
  | [] => []
  | v :: vs => whole v :: wholes vs

end

/-- The value read as a binary; `⊥` if it is not one. -/
def toBool : Value → Bool
  | .bool b => b
  | _ => false

/-- A positive number as `m × 2^e`, with `m` positive; nothing for any other value. A
rational is cut to its leading bits, which is all its logarithm needs. -/
def posParts : Value → Option (ℕ × ℤ)
  | .int k => if 0 < k then some (k.toNat, 0) else none
  | .real x =>
    match Real32.parts x with
    | some (m, e) => if 0 < m then some (m.toNat, e) else none
    | none => none
  | .rat q => if 0 < q then let (m, e, _) := Real32.leading q; some (m, e) else none
  | _ => none

/-- `floor v`: a number rounded down to an integer, and an integer itself. -/
def floor : Value → ℤ
  | .real x => Real32.floor x
  | .rat q => ⌊q⌋
  | v => v.toInt

/-- `log v`, the binary logarithm, a real; `0` when `v` is not a positive number. -/
def log (v : Value) : UInt32 :=
  match v.posParts with
  | some (m, e) => Real32.log m e
  | none => 0

/-- `floor (log v)`, computed on whole numbers with no rounding; `0` when `v` is not
a positive number. -/
def floorLog (v : Value) : ℤ :=
  match v.posParts with
  | some (m, e) => Nat.log2 m + e
  | none => 0

/-- The value read as a list; `[nil]` if it is not one. -/
def toList : Value → List Value
  | .list vs => vs
  | _ => []

/-- List indexing `L i`: item `i` of the list, counting from `0`, and `0` outside
the list. -/
def index (v : Value) (i : ℤ) : Value :=
  if 0 ≤ i then v.toList.getD i.toNat default else default

/-- `(i; j; ...)→e | v`: the value like `v` except at the path `i; j; ...`, which
is `e`. A path that leaves the list changes nothing. -/
def update : Value → List ℤ → Value → Value
  | _, [], e => e
  | .list vs, i :: is, e =>
    if 0 ≤ i ∧ i.toNat < vs.length then .list (vs.set i.toNat ((vs.getD i.toNat default).update is e))
    else .list vs
  | v, _ :: _, _ => v

/-- A value, written as the book writes it: `⊤` and `⊥` for the binaries and
`[a; b; c]` for a list. An exact rational is a fraction, `1/3`; a number with a point
is a rounded one. -/
def render : Value → String
  | .int k => toString k
  | .bool b => if b then "⊤" else "⊥"
  | .list vs => "[" ++ "; ".intercalate (vs.map render) ++ "]"
  | .real x => (Float32.ofBits x).toString
  | .rat q => s!"{q.num}/{q.den}"

/-- `a < b`: exact, unless an operand is a real and none is a rational; then integers
are converted to reals, as b4 does. -/
def ltB (a b : Value) : Bool :=
  if a.isRat || b.isRat then
    match a.toRat?, b.toRat? with
    | some p, some q => decide (p < q)
    | _, _ => Real32.lt a.toReal b.toReal
  else if a.isReal || b.isReal then Real32.lt a.toReal b.toReal
  else decide (a.toInt < b.toInt)

@[simp] theorem ltB_int (a b : ℤ) : (int a).ltB (int b) = decide (a < b) := rfl

@[simp] theorem toInt_int (k : ℤ) : (int k).toInt = k := rfl
@[simp] theorem wholeInt_int (k : ℤ) : (int k).wholeInt = k := rfl
@[simp] theorem whole_int (k : ℤ) : (int k).whole = int k := by simp [whole]
@[simp] theorem whole_bool (b : Bool) : (bool b).whole = bool b := by simp [whole]
@[simp] theorem floor_int (k : ℤ) : (int k).floor = k := rfl

/-- On an integer, `floor (log k)` is Mathlib's `Nat.log 2`, the floor of the binary
logarithm, which the proofs of Section 4.2 use. -/
theorem floorLog_int (k : ℤ) : (int k).floorLog = Nat.log 2 k.toNat := by
  by_cases h : 0 < k
  · simp [floorLog, posParts, h, Nat.log2_eq_log_two]
  · simp [floorLog, posParts, h, Int.toNat_of_nonpos (Int.not_lt.mp h)]

@[simp] theorem toBool_bool (b : Bool) : (bool b).toBool = b := rfl
@[simp] theorem toList_list (vs : List Value) : (list vs).toList = vs := rfl
@[simp] theorem update_nil (v e : Value) : v.update [] e = e := by cases v <;> rfl

/-- One-level update of a list at an index inside it is `List.set`. -/
theorem update_single {vs : List Value} {i : ℤ} (h : 0 ≤ i ∧ i.toNat < vs.length) (e : Value) :
    (list vs).update [i] e = list (vs.set i.toNat e) := by
  simp [update, h]

end Value

/-! ### Expressions -/

/-- The unary operators: `-x`, `¬x`, the length `#L`, and an integer as a real (which the b4 compiler inserts). -/
inductive UnOp where
  | neg | not | len
  /-- An integer as a real. -/
  | toReal
  /-- `–x` on a real only, which the b4 compiler uses once it knows `x` is one. -/
  | rneg
  /-- `log x`, the binary logarithm, always a real. -/
  | log
  /-- `floor x`, an integer. -/
  | floor
  /-- `floor (log x)`, an integer, exact; the parser reads `floor (log x)` as this. -/
  | floorLog
  deriving Repr, DecidableEq

/-- The binary operators. `+` is addition of integers and catenation of lists, as
in the book. -/
inductive BinOp where
  | add | sub | mul | div | mod | pow
  | eq | ne | lt | le | gt | ge
  | and | or | imp
  /-- `x / y` on b4, always a real. -/
  | rdiv
  /-- `x / y`, exact: an integer or a rational; `0` when `y` is `0`. -/
  | qdiv
  /-- `+ – × <` on reals only, which the b4 compiler uses once it knows the
  operands are reals. -/
  | radd | rsub | rmul | rlt
  deriving Repr, DecidableEq

/-- What a unary operator does. -/
def UnOp.apply : UnOp → Value → Value
  | .neg, v => if v.isReal then .real (Real32.neg v.toReal)
      else if v.isRat then .rat (-v.toRat) else .int (-v.toInt)
  | .toReal, v => .real v.toReal
  | .rneg, v => .real (Real32.neg v.toReal)
  | .not, v => .bool (!v.toBool)
  | .len, v => .int v.toList.length
  | .log, v => .real v.log
  | .floor, v => .int v.floor
  | .floorLog, v => .int v.floorLog

/-- What a binary operator does. `div` and `mod` are the book's floor division and
its remainder; `mod` takes a real that is a whole number as that integer, and `=`
and `≠` compare the numbers. `+ – ×` and `/` are on reals when an operand is one, and
are exact otherwise; b4's `/` (`rdiv`) is always on reals. On reals, `a ≤ b` is
`¬(b < a)` (which differs from IEEE 754 only for NaN). -/
def BinOp.apply : BinOp → Value → Value → Value
  | .add, .list a, .list b => .list (a ++ b)
  | .add, a, b => if a.isReal || b.isReal then .real (Real32.add a.toReal b.toReal)
      else if a.isRat || b.isRat then .ofRat (a.toRat + b.toRat)
      else .int (a.toInt + b.toInt)
  | .sub, a, b => if a.isReal || b.isReal then .real (Real32.sub a.toReal b.toReal)
      else if a.isRat || b.isRat then .ofRat (a.toRat - b.toRat)
      else .int (a.toInt - b.toInt)
  | .mul, a, b => if a.isReal || b.isReal then .real (Real32.mul a.toReal b.toReal)
      else if a.isRat || b.isRat then .ofRat (a.toRat * b.toRat)
      else .int (a.toInt * b.toInt)
  | .div, a, b => .int (a.toInt.fdiv b.toInt)
  | .mod, a, b => .int (a.wholeInt.fmod b.wholeInt)
  | .pow, a, b => if a.isReal && 0 < b.toInt then .real (Real32.pow a.toReal b.toInt.toNat)
      else if a.isRat && 0 < b.toInt then .ofRat (a.toRat ^ b.toInt.toNat)
      else .int (if 0 ≤ b.toInt then a.toInt ^ b.toInt.toNat else 0)
  | .eq, a, b => .bool (decide (a.whole = b.whole))
  | .ne, a, b => .bool (!decide (a.whole = b.whole))
  | .lt, a, b => .bool (a.ltB b)
  | .le, a, b => .bool (!b.ltB a)
  | .gt, a, b => .bool (b.ltB a)
  | .ge, a, b => .bool (!a.ltB b)
  | .and, a, b => .bool (a.toBool && b.toBool)
  | .or, a, b => .bool (a.toBool || b.toBool)
  | .imp, a, b => .bool (!a.toBool || b.toBool)
  | .rdiv, a, b => .real (Real32.div a.toReal b.toReal)
  | .qdiv, a, b => if a.isReal || b.isReal then .real (Real32.div a.toReal b.toReal)
      else .ofRat (a.toRat / b.toRat)
  | .radd, a, b => .real (Real32.add a.toReal b.toReal)
  | .rsub, a, b => .real (Real32.sub a.toReal b.toReal)
  | .rmul, a, b => .real (Real32.mul a.toReal b.toReal)
  | .rlt, a, b => .bool (Real32.lt a.toReal b.toReal)

/-- The states of the language: every variable holds a value. -/
abbrev St := Spec.State ℕ Value

/-- Expressions over the state. -/
inductive Exp where
  /-- A literal. -/
  | lit (v : Value)
  /-- A variable. -/
  | var (x : ℕ)
  /-- A unary operator. -/
  | un (op : UnOp) (a : Exp)
  /-- A binary operator. -/
  | bin (op : BinOp) (a b : Exp)
  /-- The empty list `[nil]`. -/
  | nil
  /-- An item followed by a list: `[a; b; c]` is `cons a (cons b (cons c nil))`. -/
  | cons (a rest : Exp)
  /-- Indexing `L i`. -/
  | index (a i : Exp)
  /-- `if c then a else b`. -/
  | cond (c a b : Exp)
  deriving Repr, DecidableEq

/-- The value of an expression in a state. -/
def Exp.eval : Exp → St → Value
  | .lit v, _ => v
  | .var x, s => s x
  | .un op a, s => op.apply (a.eval s)
  | .bin op a b, s => op.apply (a.eval s) (b.eval s)
  | .nil, _ => .list []
  | .cons a r, s => .list (a.eval s :: (r.eval s).toList)
  | .index a i, s => (a.eval s).index (i.eval s).toInt
  | .cond c a b, s => if (c.eval s).toBool then a.eval s else b.eval s

/-- `floor a`. The floor of a logarithm is its own operator, which does not round. -/
def Exp.floor : Exp → Exp
  | .un .log a => .un .floorLog a
  | a => .un .floor a

/-- An expression as a condition. -/
def Exp.test (c : Exp) (s : St) : Bool := (c.eval s).toBool

/-- The literal list `[a; b; ...]`. -/
def Exp.ofList : List Exp → Exp
  | [] => .nil
  | a :: as => .cons a (ofList as)

/-- The items of a list literal `[a; b; …]`. -/
def Exp.items? : Exp → Option (List Exp)
  | .nil => some []
  | .cons a r => r.items?.map (a :: ·)
  | _ => none

@[simp] theorem Exp.items?_ofList : ∀ es : List Exp, (Exp.ofList es).items? = some es
  | [] => rfl
  | e :: es => by simp [Exp.ofList, Exp.items?, Exp.items?_ofList es]

/-! ### Programs -/

/-- Programs of the language. -/
abbrev P := Prog ℕ Value

/-- `x:= e`. -/
def assign (x : ℕ) (e : Exp) : P := .assign x e.eval

/-- `A i j ...:= e`, which is *by definition* the book's `A:= (i; j; ...)→e | A`
(Section 5.1.0: "change `A i:= e` to `A:= i→e | A` before applying any
programming theory"). -/
def assignIdx (x : ℕ) (idx : List Exp) (e : Exp) : P :=
  .assign x fun s => (s x).update (idx.map fun i => (i.eval s).toInt) (e.eval s)

/-- `if c then p else q`. -/
def ifThen (c : Exp) (p q : P) : P := .cond c.test p q

/-- `while c do p od`. -/
def loop (c : Exp) (p : P) : P := .whileDo c.test p

/-- `new x := e in p end`. -/
def declare (x : ℕ) (e : Exp) (p : P) : P := .newLocal x e.eval p

/-- `ensure c`. -/
def ensure (c : Exp) : P := .ensure c.test

/-- `assert c`. -/
def assert (c : Exp) : P := .assert c.test

/-- The initial state: every variable `0`. -/
def init : St := fun _ => default

/-- The initial state with some variables given. -/
def initWith (xs : List (ℕ × Value)) : St :=
  xs.foldl (fun s (x, v) => Function.update s x v) init

/-- Whether a program can assign to the variable `x`: the syntactic check that a
for-loop's body leaves its index alone ("it cannot be assigned within `P`",
Section 5.2.3). A local declaration of `x` hides the assignments inside it; a
call is not looked into. -/
def assigns (x : ℕ) : P → Bool
  | .assign y _ => y == x
  | .seq p q => assigns x p || assigns x q
  | .cond _ p q => assigns x p || assigns x q
  | .or p q => assigns x p || assigns x q
  | .par _ p q => assigns x p || assigns x q
  | .prob _ p q => assigns x p || assigns x q
  | .whileDo _ p => assigns x p
  | .newLocal y _ p => y != x && assigns x p
  | .assignAt _ _ => true
  | _ => false

/-! ### Channels, Section 9.1.1

"Communication on channel `c` is described by two infinite strings `Mc` and `Tc`
called the message script and the time script, and two extended natural
variables `rc` and `wc` called the read cursor and the write cursor", with
`c! e = Mw=e ∧ Tw = t ∧ (w:= w+1)`, `c? = r:= r+1`, `c = M r–1`, `√c = T r ≤ t`.

A sequential program sees of the message script only the messages written so
far, or supplied to it: a channel here is a list variable holding that prefix of
`Mc`, whose length is the write cursor, and a hidden read cursor. Output appends
to the list; input advances the read cursor, and when no message is there it
waits — an assertion that the cursor is inside the list, so that with a clock the
wait is until `∞` (the book's input "must wait" for a message that never comes),
and without one there is no poststate. The time script is not kept. -/

/-- `c! e`: the message `e` is written at the write cursor, the length of the
script so far, which moves on. A variable never assigned is an empty script. -/
def output (M : ℕ) (e : Exp) : P := .assign M fun s => .list ((s M).toList ++ [e.eval s])

/-- `c?`: wait for a message, then move the read cursor past it. -/
def input (M r : ℕ) : P :=
  .seq (.assert fun s => decide ((s r).toInt < ((s M).toList.length : ℤ)))
    (.assign r fun s => .int ((s r).toInt + 1))

/-- `c`, the last message read: `M r–1`. -/
def message (M r : ℕ) : Exp := .index (.var M) (.bin .sub (.var r) (.lit (.int 1)))

/-- `√c`: a message is there to be read. -/
def check (M r : ℕ) : Exp := .bin .lt (.var r) (.un .len (.var M))

/-- Output is the book's `Mw = e ∧ (w:= w+1)` on the part of the script written
so far: the message at the write cursor `w = #M` is `e`, the cursor moves on, and
the messages before it are unchanged. -/
theorem denote_output {M : ℕ} {e : Exp} {s s' : St} (h : denote (output M e) s s') :
    (s' M).toList[(s M).toList.length]? = some (e.eval s) ∧
      (s' M).toList.length = (s M).toList.length + 1 ∧
      (s' M).toList.take (s M).toList.length = (s M).toList ∧ ∀ y, y ≠ M → s' y = s y := by
  have hs : s' = Function.update s M (.list ((s M).toList ++ [e.eval s])) := h
  subst hs
  refine ⟨by simp, by simp, by simp, fun y hy => Function.update_of_ne hy _ _⟩

/-! ### Probabilistic choice, Section 5.7 -/

/-- The probability `a/b` read off two integer expressions; `0` when `b` is. -/
def ratio (a b : Exp) (s : St) : ℚ := ((a.eval s).toInt : ℚ) / ((b.eval s).toInt : ℚ)

/-- `if a/b then p else q`: `p` with probability `a/b`, `q` otherwise. -/
def probIf (a b : Exp) (p q : P) : P := .prob (ratio a b) p q

/-- The body of `x:= rand n` (Section 5.7, "`rand n` has value `r` with
probability `(r: 0,..n) / n`"): with the bound in `hn` and a counter in `hi`
starting at `0`, take the counter's value with probability `1/(n – i)`, and
otherwise count on. Each value below `n` is taken with probability `1/n`. -/
def randBody (k x hn hi : ℕ) : P :=
  ifThen (.bin .ge (.var hi) (.bin .sub (.var hn) (.lit (.int 1)))) (assign x (.var hi))
    (probIf (.lit (.int 1)) (.bin .sub (.var hn) (.var hi)) (assign x (.var hi))
      (.seq (assign hi (.bin .add (.var hi) (.lit (.int 1)))) (.call k)))

/-! ### Whole programs -/

/-- A program as the command line runs it: named specifications, each with the
program that refines it, and a main program. -/
structure Program where
  /-- The main program. -/
  main : P
  /-- The definitions: specification `k` is refined by its program. -/
  defs : List (ℕ × P)
  /-- The names of the variables: variable `k` is written `names[k]`. -/
  names : List String
  /-- The names of the specifications, the loops' generated ones included. -/
  procs : List String

/-- The program refining specification `k`; a name with no definition has no
behaviour. -/
def Program.body (prog : Program) (k : ℕ) : P :=
  (prog.defs.lookup k).getD (.ensure fun _ => false)

/-- The definitions of a program, as the interpreter reads them. -/
@[instance_reducible] def Program.env (prog : Program) : Defs ℕ Value := ⟨prog.body⟩

/-- Run a program once. -/
def Program.run (prog : Program) (fuel : ℕ) (s : St) : Option St :=
  letI := prog.env; Interpreter.run fuel prog.main s

/-- Every poststate of a program within the fuel. -/
def Program.runAll (prog : Program) (fuel : ℕ) (s : St) : List St :=
  letI := prog.env; Interpreter.runAll fuel prog.main s

/-- Run a program once on the clock. -/
def Program.runT (prog : Program) (fuel : ℕ) (st : Timed.TState ℕ Value) :
    Option (Timed.TState ℕ Value) :=
  letI := prog.env; Timed.runT fuel prog.main st

/-- Run a program once, on a state kept in an array: what the command line runs. -/
def Program.runFast (prog : Program) (fuel : ℕ) (a : Array Value) : Option (Array Value) :=
  letI := prog.env; Interpreter.runFast fuel prog.main a

/-- It computes what `Program.run` computes. -/
theorem Program.runFast_eq (prog : Program) (fuel : ℕ) (a : Array Value) :
    (prog.runFast fuel a).map toFun = prog.run fuel (toFun a) :=
  letI := prog.env; Interpreter.runFast_eq fuel prog.main a

/-- Run a program once on the clock, on a state kept in an array. -/
def Program.runTFast (prog : Program) (fuel : ℕ) (st : Array Value × ℕ∞) :
    Option (Array Value × ℕ∞) :=
  letI := prog.env; Timed.runTFast fuel prog.main st

/-- It computes what `Program.runT` computes. -/
theorem Program.runTFast_eq (prog : Program) (fuel : ℕ) (st : Array Value × ℕ∞) :
    (prog.runTFast fuel st).map Timed.toTState = prog.runT fuel (Timed.toTState st) :=
  letI := prog.env; Timed.runTFast_eq fuel prog.main st

/-- The distribution of a program's final states (Section 5.7). -/
def Program.runDist (prog : Program) (fuel : ℕ) (s : St) : List (St × ℚ) :=
  letI := prog.env; Interpreter.runDist fuel prog.main s

/-- Every timed poststate of a program within the fuel. -/
def Program.runAllT (prog : Program) (fuel : ℕ) (st : Timed.TState ℕ Value) :
    List (Timed.TState ℕ Value) :=
  letI := prog.env; Timed.runAllT fuel prog.main st

/-! ### Array element assignment is the book's -/

/-- With no index, element assignment is plain assignment. -/
theorem assignIdx_nil (x : ℕ) (e : Exp) : assignIdx x [] e = assign x e := by
  simp [assignIdx, assign, Value.update_nil]

/-- Setting item `k` of a list, read item by item. -/
theorem getElem?_set_ite {vs : List Value} {k : ℕ} (h : k < vs.length) (v : Value) (j : ℕ) :
    (vs.set k v)[j]? = if j = k then some v else vs[j]? := by
  by_cases hj : j = k
  · subst hj; simp [h]
  · simp [hj, Ne.symm hj]

/-- **Array element assignment**, Section 5.1.0:
`A i:= e = A′i = e ∧ (∀j· j⧧i ⇒ A′j = A j) ∧ x′=x ∧ y′=y ∧ ...`, for a list
variable `A` and an index `i` inside it. The list after is described item by item:
at `i` it is `e`, everywhere else (including past its end) it is the list before;
every other variable is unchanged. -/
theorem denote_assignIdx_iff {A : ℕ} {i e : Exp} {s s' : St} {vs : List Value}
    (hA : s A = .list vs) (hi : 0 ≤ (i.eval s).toInt ∧ (i.eval s).toInt.toNat < vs.length) :
    denote (assignIdx A [i] e) s s' ↔
      (∃ ws, s' A = .list ws ∧
        ∀ j : ℕ, ws[j]? = if j = (i.eval s).toInt.toNat then some (e.eval s) else vs[j]?) ∧
      ∀ y, y ≠ A → s' y = s y := by
  have hupd : (s A).update [(i.eval s).toInt] (e.eval s) =
      .list (vs.set (i.eval s).toInt.toNat (e.eval s)) := by
    rw [hA]; exact Value.update_single hi _
  simp only [assignIdx, denote_assign, Spec.assign, List.map_cons, List.map_nil]
  constructor
  · rintro rfl
    refine ⟨⟨_, by rw [Function.update_self, hupd], fun j => ?_⟩, fun y hy => ?_⟩
    · exact getElem?_set_ite hi.2 _ j
    · exact Function.update_of_ne hy _ _
  · rintro ⟨⟨ws, hws, hj⟩, hy⟩
    funext y
    by_cases hyA : y = A
    · subst hyA
      rw [Function.update_self, hupd, hws]
      congr 1
      apply List.ext_getElem?
      intro j
      rw [hj, getElem?_set_ite hi.2]
    · rw [Function.update_of_ne hyA, hy y hyA]

/-- The Substitution Law is sound for element assignment once it is written as
the book says: `A i:= e. P` is `P` with `(i→e | A)` for `A`. -/
theorem denote_assignIdx_seq (A : ℕ) (idx : List Exp) (e : Exp) (Q : Spec St) :
    Spec.seq (denote (assignIdx A idx e)) Q = fun s s' =>
      Q (Function.update s A ((s A).update (idx.map fun i => (i.eval s).toInt) (e.eval s))) s' := by
  funext s s'
  simp [assignIdx, Spec.seq, Spec.assign]

/-! ### Demonstrations -/

namespace Demo

/-- A list of `n` zeros, as a literal. -/
def zeros (n : ℕ) : Value := .list (List.replicate n (.int 0))

/-- The whole numbers among the reals, by their bits: `5`, `-5`, `0`, `-0`, `1`,
`2^23 + 1` and `2^24` are; `2.5`, `0.5`, the least real above `0`, `∞` and NaN are not. -/
theorem whole?_bits :
    [0x40A00000, 0xC0A00000, 0, 0x80000000, 0x3F800000, 0x4B000001, 0x4B800000,
      0x40200000, 0x3F000000, 1, 0x7F800000, 0x7FC00000].map Real32.whole? =
      [some 5, some (-5), some 0, some 0, some 1, some 8388609, some 16777216,
        none, none, none, none, none] := by decide +kernel

/-- `=` and `≠` between a real and an integer, either way round, and in lists:
`5.0 = 5`, `5 = 5.0`, `5.0 = 6`, `2.5 = 2`, `2.5 = 2.5`, `-0.0 = 0`, `5.0 = ⊤`,
`[5.0; 2.5] = [5; 2.5]`. -/
theorem eq_real :
    [(Value.real 0x40A00000, Value.int 5), (.int 5, .real 0x40A00000), (.real 0x40A00000, .int 6),
      (.real 0x40200000, .int 2), (.real 0x40200000, .real 0x40200000), (.real 0x80000000, .int 0),
      (.real 0x40A00000, .bool true),
      (.list [.real 0x40A00000, .real 0x40200000], .list [.int 5, .real 0x40200000])].map
      (fun (a, b) => (BinOp.apply .eq a b, BinOp.apply .ne a b)) =
      [true, true, false, false, true, true, false, true].map
        (fun b => (Value.bool b, Value.bool !b)) := by decide +kernel

/-- `mod` on reals that are whole numbers: `5.0 mod 2`, `-5.0 mod 2`, `6.0 mod 2`,
`7 mod 5.0`, `5.0 mod -2`. -/
theorem mod_real :
    [(Value.real 0x40A00000, Value.int 2), (.real 0xC0A00000, .int 2), (.real 0x40C00000, .int 2),
      (.int 7, .real 0x40A00000), (.real 0x40A00000, .int (-2))].map
      (fun (a, b) => BinOp.apply .mod a b) =
      [.int 1, .int 1, .int 0, .int 2, .int (-1)] := by decide +kernel

/-- The two examples of Section 5.1.0, on a list variable `A` (variable `0`) and an
index `i` (variable `1`). First: `A 2:= 3. i:= 2. A i:= 4`, after which
`A i = A 2` "should equal ⊤". -/
def arrayExample₁ : P :=
  .seq (assignIdx 0 [.lit (.int 2)] (.lit (.int 3)))
    (.seq (assign 1 (.lit (.int 2))) (assignIdx 0 [.var 1] (.lit (.int 4))))

/-- The run: `A` ends as `[0; 0; 4; 0; 0]` and `i` as `2`, so `A i = A 2`. -/
theorem arrayExample₁_run :
    (run 10 arrayExample₁ (initWith [(0, zeros 5)])).map (fun s => (s 0, s 1)) =
      some (.list [.int 0, .int 0, .int 4, .int 0, .int 0], .int 2) := rfl

theorem arrayExample₁_test :
    (run 10 arrayExample₁ (initWith [(0, zeros 5)])).map
      (fun s => (Exp.bin .eq (.index (.var 0) (.var 1)) (.index (.var 0) (.lit (.int 2)))).test s) =
      some true := rfl

/-- Second: `A 2:= 2. A(A 2):= 3`, after which `A 2 = 2` "should equal ⊥ because
`A 2 = 3` just before the final binary expression". -/
def arrayExample₂ : P :=
  .seq (assignIdx 0 [.lit (.int 2)] (.lit (.int 2)))
    (assignIdx 0 [.index (.var 0) (.lit (.int 2))] (.lit (.int 3)))

theorem arrayExample₂_run :
    (run 10 arrayExample₂ (initWith [(0, zeros 5)])).map (fun s => (s 0).index 2) =
      some (.int 3) := rfl

/-- A two-dimensional element assignment, `A 1 2:= 7` on a 2-by-3 array. -/
theorem twoDim_run :
    (run 10 (assignIdx 0 [.lit (.int 1), .lit (.int 2)] (.lit (.int 7)))
      (initWith [(0, .list [zeros 3, zeros 3])])).map (fun s => s 0) =
      some (.list [zeros 3, .list [.int 0, .int 0, .int 7]]) := rfl

end Demo

end Aptop.ProgramTheory.Interpreter.Lang
