import Aptop.ProgramTheory.B4Lang
import B4.Asm

/-!
# The code a program compiles to, as b4 assembly

`interp --b4-code` prints what the compiler of `CompileB4` lays down for a program:
the bytes of `CompileB4.compile`, the function `compile_correct` is about, read back
into b4a, the assembly language of the b4 machine. Nothing here compiles anything;
the listing is made from the bytes alone, and the layout only says which address
belongs to which name.

A listing could still misread a byte. So it is assembled again, with b4's own
assembler (`B4.Asm.assemble`), and is refused unless that gives the very bytes the
compiler laid down (`listing`).

In b4a, `:name` puts a label, `@x` and `!x` fetch and store the variable `x`, `$2` is
a number, a bare word that is no operation is a call, `rt` returns, `jm` jumps and
`h0 07` hops over the jump after it when the top of the stack is `0`.
-/

namespace Aptop.ProgramTheory.Interpreter.Lang.B4Listing

open Aptop.ProgramTheory.CompileB4 B4

/-- The two-letter name of an operation without an operand. -/
def opName (b : UInt8) : Option String :=
  ["ad", "sb", "ml", "dv", "md", "sh", "an", "or", "xr", "nt", "eq", "lt", "du", "sw", "ov",
    "zp", "dc", "cd", "rb", "ri", "wb", "wi", "rs", "ls", "rt", "fa", "fs", "fm", "fd", "fl",
    "fi", "rn", "ct", "c0", "c1", "c2", "n1", "c4", "io", "db", "hl"].find? fun s =>
      Asm.opcode s == some b

/-- `n` in hex, in capitals as b4a reads it, at least `w` digits. -/
def hex (w n : ℕ) : String :=
  let ds := (Nat.toDigits 16 n).map Char.toUpper
  String.ofList (List.replicate (w - ds.length) '0' ++ ds)

/-- One instruction: its operation, its operand if it has one, and where it is. -/
structure Instr where
  /-- Its address. -/
  at_ : ℕ
  /-- The operation. -/
  op : UInt8
  /-- The operand of `li`, `cl`, `jm` (four bytes) or of a hop (one). -/
  arg : Option ℕ := none

/-- Read bytes as instructions, from address `a`. -/
def instrs (a : ℕ) : List UInt8 → Except String (List Instr)
  | [] => .ok []
  | op :: rest =>
    if op == 0x97 || op == 0x9A || op == 0x9D then
      match rest with
      | b₀ :: b₁ :: b₂ :: b₃ :: rest => do
        let n := b₀.toNat + 256 * (b₁.toNat + 256 * (b₂.toNat + 256 * b₃.toNat))
        .ok (⟨a, op, some n⟩ :: (← instrs (a + 5) rest))
      | _ => .error "the code ends inside an instruction"
    else if op == 0x96 || op == 0x9B || op == 0x9C || op == 0x9F then
      match rest with
      | b :: rest => do .ok (⟨a, op, some b.toNat⟩ :: (← instrs (a + 2) rest))
      | _ => .error "the code ends inside an instruction"
    else do .ok (⟨a, op, none⟩ :: (← instrs (a + 1) rest))

/-- The label of the variable `w`: `w`, or `%w` where b4a would read `@w` or `:w` as
a register or an address, or where `w` is a label of the code: `main`, `L1`, or a
named statement's, which starts with `_`. No name of the language has a `%`. -/
def varLabel (w : String) : String :=
  let code := w == "main" || w.startsWith "_" || (w.startsWith "L" && (w.drop 1).all Char.isDigit)
  if code || (Asm.regNum? w).isSome || (Asm.unhex? w).isSome then "%" ++ w else w

/-- The label of the named statement `k`: `_` and its name. A specification that stands
for itself, such as `z′ = x ^ y`, is no word of b4a, so its label is `_spec#k`, and a
comment says what it is. No name of the language has a `#`. -/
def procLabel (specs procs : List String) (k : ℕ) : String :=
  let w := procs.getD k (toString k)
  if specs.contains w then s!"_spec#{k}" else "_" ++ w

/-- The instructions as lines of b4a: `vars` and `labels` name addresses. A line ends
after a store, a jump, a call, a return and the final `hl`, and before a label. -/
partial def lines (vars labels : List (ℕ × String)) : List Instr → List String → List String
  | [], cur => if cur.isEmpty then [] else ["      " ++ " ".intercalate cur.reverse]
  | i :: rest, cur =>
    let flush := if cur.isEmpty then [] else ["      " ++ " ".intercalate cur.reverse]
    let (flush, cur) := match labels.lookup i.at_ with
      | some l => (flush ++ [":" ++ l], [])
      | none => ([], cur)
    let target := fun (n : ℕ) => match labels.lookup n with
      | some l => l
      | none => "$" ++ hex 1 n
    -- A variable's fetch and store are two instructions, written as one word.
    let (word, stop, rest) := match i.op, i.arg, rest with
      | 0x97, some n, ⟨_, 0x93, _⟩ :: rest' => match vars.lookup n with
        | some x => ("@" ++ x, false, rest')
        | none => ("li $" ++ hex 1 n, false, rest)
      | 0x97, some n, ⟨_, 0x95, _⟩ :: rest' => match vars.lookup n with
        | some x => ("!" ++ x, true, rest')
        | none => ("li $" ++ hex 1 n, false, rest)
      | 0x97, some n, _ => ("li $" ++ hex 1 n, false, rest)
      | 0x9D, some n, _ => (match labels.lookup n with
          | some l => l
          | none => "cl $" ++ hex 1 n, true, rest)
      | 0x9A, some n, _ => ("jm " ++ (if (labels.lookup n).isSome then ">" else "") ++ target n, true, rest)
      | 0x96, some n, _ => ("lb " ++ hex 2 n, false, rest)
      | 0x9B, some n, _ => ("hp " ++ hex 2 n, false, rest)
      | 0x9C, some n, _ => ("h0 " ++ hex 2 n, false, rest)
      | 0x9F, some n, _ => ("nx " ++ hex 2 n, false, rest)
      | op, _, _ =>
        if 0x20 ≤ op && op < 0x40 then ("@" ++ String.singleton (Char.ofNat (op.toNat + 0x20)), false, rest)
        else if 0x40 ≤ op && op < 0x60 then ("!" ++ String.singleton (Char.ofNat op.toNat), true, rest)
        else ((opName op).getD (hex 2 op.toNat), op == 0x9E || op == 0xFF, rest)
    if stop then flush ++ ["      " ++ " ".intercalate (word :: cur).reverse] ++ lines vars labels rest []
    else flush ++ lines vars labels rest (word :: cur)

/-- **The listing** of the code of `p` under the layout `L`: the variables of `names`
by name (`varLabel`), the named statement `k` by `procLabel`, as `_` and its name (b4a would read `P` as a
register and `EvenP` as a hex digit), the main program as `main`. An error, unless b4's
assembler makes the compiler's bytes from it again. -/
def listing (L : Layout) (names procs specs : List String) (p : Stmt) : Except String String := do
  let bytes := CompileB4.compile L p
  let is ← instrs 0x100 bytes
  let vars := (names.zipIdx.filter fun (_, k) => L.arrayAt k == none).map fun (w, k) =>
    (L.addr k, varLabel w)
  let entries := L.keys.map fun k => (L.entry k, procLabel specs procs k)
  let known := entries ++ [(L.start, "main")]
  let jumps := (is.filterMap fun i => if i.op == 0x9A then i.arg else none).eraseDups.filter
    fun a => (known.lookup a).isNone && is.any (·.at_ == a)
  let labels := known ++ (jumps.mergeSort (· ≤ ·)).zipIdx.map fun (a, k) => (a, s!"L{k + 1}")
  let cells := vars.map fun (a, x) => s!":{hex 4 a} :{x}"
  let notes := (L.keys.filter fun k => specs.contains (procs.getD k "")).map fun k =>
    s!"# {procLabel specs procs k} is {procs.getD k ""}"
  let text := "\n".intercalate (notes ++ ":0100" :: lines vars labels is [] ++ cells) ++ "\n"
  let again ← Asm.assemble text
  if again.org != 0x100 || again.code != bytes then
    throw "the listing does not assemble to the compiler's code"
  .ok text

/-- The listings of a program's processes, one for each, laid out as `B4Program.run`
lays them out for the same start. -/
def ofToks (names : List String) (ts : Demo.Toks) (bp : B4Program) (s : St) :
    Except String (List (String × ℕ)) := do
  if (bp.procs ++ bp.defs.map (·.2)).any (·.backtracks) then
    throw "the code of a program that backtracks ('or', 'ensure') is not listed"
  let (_, st) ← parseToksRaw true names ts (float := true)
  let (bp, s, _, _) ← bp.prepare s
  let L := bp.layout s
  let specs := ts.filterMap fun | .spec w => some w | _ => none
  bp.procs.mapM fun p => do .ok (← listing L bp.names st.procs specs p, (CompileB4.compile L p).length)

end Aptop.ProgramTheory.Interpreter.Lang.B4Listing
