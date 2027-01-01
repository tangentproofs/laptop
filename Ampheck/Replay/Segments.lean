import Ampheck.Twins

/-!
# Tests: a step in a long association

`Proof.reachFrom` does not zoom out of one segment of an association into another.
These tests show that this loses no step and adds none, on lines short enough for the
full search, and that a step in a state of fifteen variables is checked. Each is
evaluated when this file is built.
-/

namespace Ampheck.Replay.Segments

/-- `Proof.reachFrom` without the restriction: it zooms into every part of every
level, segments of segments among them. -/
def reachAll (name : String) (target : Expr) : Nat → Nat → Doc → List Proof.Reach
  | k, fuel, d =>
      let here := (d.suggestions.filter (·.law.toLower == name.toLower)).flatMap fun s =>
        (Proof.holeBinds s target).filterMap fun b => do
          let d' ← (d.applySuggestion s b).toOption
          let d'' ← (Proof.zoomOutN k d').toOption
          Proof.rootStep d''
      let deeper := match fuel, d.focusLine? with
        | f + 1, some fl => ((Doc.parts fl.expr).filter Part.zoomable).flatMap fun p =>
            match d.step (.zoomIn p) with
            | .ok d' => reachAll name target (k + 1) f d'
            | .error _ => []
        | _, _ => []
      here ++ deeper

/-- The laws and the state the lines below are read in. -/
def cx : Ctx :=
  { laws := Laws.boolean ++ Laws.power ++ Laws.number
    prog := { state := [("y", .var "nat"), ("x", .var "int"), ("z", .var "int")] } }

/-- What the restricted search and the full one write, in every direction, up to
the bracketing of associations: `none` when the line does not parse, and otherwise
whether each has every step of the other, and how many steps the two have. -/
def compare (name line target : String) : Option (Bool × Bool × Nat × Nat) := do
  let a ← (Parser.expr line).toOption
  let b ← (Parser.expr target).toOption
  let ty := (a.tyOf?).getD .boolean
  let key (r : Proof.Reach) := (r.op, r.expr.normAssoc, r.premise)
  let both := [Dir.down, .same, .up].map fun dir =>
    let named := cx.laws.filter (·.name.toLower == name.toLower)
    let all := match ({ laws := named, prog := cx.prog } : Doc).step (.start ty dir a) with
      | .ok d => (reachAll name b 0 Proof.maxDepth d).map key
      | .error _ => []
    ((Proof.reach cx ty dir name b a).map key, all)
  return (both.all fun (new, all) => new.all all.contains,
    both.all fun (new, all) => all.all new.contains,
    (both.map (·.1.length)).sum, (both.map (·.2.length)).sum)

/-- Whether the two searches write the same lines, and write at least one. -/
def agree (name line : String) (target : String := "⊤") : Bool :=
  match compare name line target with
  | some (sound, complete, n, _) => sound && complete && n != 0
  | none => false

-- A programming rule on one operand, on a run of operands, and below both.
#guard agree "ok" "y > 0 ∧ ok ∧ x = 1 ∧ z = 1"
#guard agree "ok" "y > 0 ∧ (y′ = y ∧ x′ = x) ∧ z′ = z ∧ x = 1"
#guard agree "ok" "x:= 1. ok. z:= 2. ok"
#guard agree "assignment" "x = 1 ∨ (x:= 1) ∨ y > 0 ∨ (z:= 2)"
#guard agree "substitution law" "x = 1 ∧ (y:= y-1. x′ = y ∧ z′ = z) ∧ y > 0 ∧ z = 1"
#guard agree "substitution law" "x:= y. x:= x+1. z:= x. x′ = x"
#guard agree "one point" "x = 1 ∧ (∃n: nat· n = y ∧ x = n ∧ z = n) ∧ z = 1"
-- A law that needs a run of operands, and one inside the operands of a run.
#guard agree "idempotent" "x = 1 ∧ y > 0 ∧ y > 0 ∧ z = 1"
#guard agree "idempotent" "x = 1 ∧ (y > 0 ∨ y > 0) ∧ z = 1 ∧ even y"
-- A fact of the context, and a premise the context settles or leaves open: an operand
-- gains at least the facts that the segments around it gain.
#guard agree "context" "x = 1 ∧ y > 0 ∧ (x = 1 ∨ z = 1) ∧ z = 1"
#guard agree "context" "x = 1 ∨ y > 0 ∨ (x = 1 ∧ z = 1) ∨ z = 1"
#guard agree "power" "y > 0 ∧ x = 1 ∧ z = x×x^(y-1) ∧ z = 1"
#guard agree "power" "y > 0 ∧ z = 1 + x×x^(y-1) + x ∧ z = 1"
-- Numbers: sums are monotonic, products are neutral.
#guard agree "power" "1 + x×x^(y-1) + z + 2"

/-- A calculation of two steps in a state of `n` integer variables: `x0:= x0+1` and
then `x1:= x1+1`, by the assignment rule and then the substitution law. `v` is the
last line's final value of the last variable, which is itself when nothing is wrong. -/
def twoSteps (n : Nat) (hint v : String) : String :=
  let names := (List.range n).map fun i => s!"x{i}"
  let final (val : String → String) := String.intercalate " ∧ " (names.map fun x => s!"{x}′ = {val x}")
  let second := final fun x => if x == "x1" then "x1+1" else x
  let last := final fun x =>
    if x == "x0" || x == "x1" then x ++ "+1" else if x == s!"x{n-1}" then v else x
  String.intercalate "\n" [
    s!"state {String.intercalate ", " names}: int",
    s!"theorem t: (x0:= x0+1. x1:= x1+1) ≡ ({last})",
    "    x0:= x0+1. x1:= x1+1    assignment",
    s!"=   x0:= x0+1. ({second})    {hint}",
    s!"=   {last}"]

/-- Whether the kernel checks a calculation file. -/
def checks (text : String) : Bool := (Proof.checkFile text).toOption.isSome

-- Fifteen variables, where the time of the full search, which grows about four times
-- with each variable, is hours.
#guard checks (twoSteps 15 "substitution law" "x14")
-- A wrong last line is refused, and so is a law that does not make the step.
#guard !checks (twoSteps 15 "substitution law" "x13")
#guard !checks (twoSteps 15 "assignment" "x14")

end Ampheck.Replay.Segments
