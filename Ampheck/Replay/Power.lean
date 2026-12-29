import Ampheck.Twins

/-!
# Tests: powers, halves, parity and the logarithm

What `Ampheck.Proofs.FastExp` does not show: how the notation is read and written,
which steps the kernel *refuses*, and which premises it leaves open. Each is
evaluated when this file is built.
-/

namespace Ampheck.Replay.Power

/-- What an expression is written back as; the error when it does not parse. -/
def back (s : String) : String :=
  match Parser.expr s with
  | .ok e => if (Parser.expr e.render).toOption == some e then e.render else "changed: " ++ e.render
  | .error _ => "refused"

#guard back "z*x^y" == "z × x^y"
#guard back "(z*x)^(y-1)" == "(z × x)^(y - 1)"
#guard back "(x^y)^z" == "(x^y)^z"
#guard back "x^y^z" == "refused"
#guard back "even y ∧ y > 0" == "even y ∧ y > 0"
#guard back "even (y-1)" == "even (y - 1)"
#guard back "even y-1" == "even y - 1"
#guard back "t+1+log (y div 2)" == "t + 1 + log (y div 2)"
#guard back "log y^2" == "log y^2"
#guard back "log (y^2)" == "log (y^2)"
#guard back "x^log y" == "x^log y"
#guard back "a div b × c" == "a div b × c"
#guard back "a × (b div c)" == "a × (b div c)"
#guard back "¬even y" == "¬even y"
#guard back "even" == "refused"
#guard back "div y" == "refused"

/-- A calculation of two lines in a state of natural `y` and integer `x`, `z`:
`"yes"` when the kernel checks it and nothing is left open, the open premises when
there are some, and `"no"` when it refuses the step — as it does when a premise is
open below the outermost operator, where it could not be recorded. -/
def step (claim a hint b : String) : String :=
  let text := "state y: nat\nstate x, z: int\nlaws boolean power refinement\ntheorem t: " ++ claim
    ++ "\n    " ++ a ++ "    " ++ hint ++ "\n=   " ++ b ++ "\n"
  match Proof.checkFile text with
  | .error _ => "no"
  | .ok cs =>
      let open_ := cs.flatMap fun c => c.steps.flatMap fun s =>
        match s with | .lawIf _ qs _ => qs.map Expr.render | .lean _ => ["left to Lean"] | _ => []
      if open_.isEmpty then "yes" else String.intercalate "; " open_

/-- `step` for a step whose claim is the step itself. -/
def eqStep (a hint b : String) : String := step s!"({a}) ≡ ({b})" a hint b

-- A power takes in a factor only where the exponent is known to be positive.
#guard eqStep "y > 0 ∧ z = x×x^(y-1)" "power" "y > 0 ∧ z = x^y" == "yes"
#guard eqStep "z = x×x^(y-1)" "power" "z = x^y" == "y > 0"
#guard eqStep "y > 0 ∨ z = x×x^(y-1)" "power" "y > 0 ∨ z = x^y" == "no"
-- Squaring and halving needs an even exponent.
#guard eqStep "even y ∧ z = (x×x)^(y div 2)" "square" "even y ∧ z = x^y" == "yes"
#guard eqStep "odd y ∧ z = (x×x)^(y div 2)" "square" "odd y ∧ z = x^y" == "no"
-- A premise that is a conjunction needs both conjuncts, from anywhere around it.
#guard eqStep "even y ∧ y > 0 ∧ z = log (y div 2) + 1" "log half" "even y ∧ y > 0 ∧ z = log y" == "yes"
#guard eqStep "y > 0 ∧ (even y ∧ z = log (y div 2) + 1)" "log half" "y > 0 ∧ (even y ∧ z = log y)" == "yes"
#guard eqStep "even y ∧ z = log (y div 2) + 1" "log half" "even y ∧ z = log y" == "no"
-- `y` is natural and `x` is not, so only `y` is positive when it is not zero.
#guard eqStep "¬y = 0" "positive" "y > 0" == "yes"
#guard eqStep "¬x = 0" "positive" "x > 0" == "x: nat"
#guard eqStep "¬y-1 = 0" "positive" "y-1 > 0" == "y - 1: nat"
#guard eqStep "¬y div 2 = 0" "positive" "y div 2 > 0" == "yes"
-- The laws say no more than they say.
#guard eqStep "x^0 = z" "power zero" "0 = z" == "no"
#guard eqStep "even (y-1)" "odd less one" "even y" == "no"
#guard eqStep "¬even y" "not even" "even y" == "no"

-- Arithmetic reads a power as an unknown: equal texts are equal, and no more.
#guard eqStep "z = 1×x^y" "arithmetic" "z = x^y" == "yes"
#guard eqStep "z×x^y = x^y×z" "arithmetic" "⊤" == "yes"
#guard eqStep "x^2 = x×x" "arithmetic" "⊤" == "no"
#guard eqStep "log (y+y) = 2×log y" "arithmetic" "⊤" == "no"

-- Halving a natural variable leaves it natural; subtracting may not, and says so.
#guard step "(y:= y div 2. x′ = y) ≡ x′ = y div 2" "y:= y div 2. x′ = y" "substitution law"
  "x′ = y div 2" == "yes"
#guard step "(y:= y-1. x′ = y) ≡ x′ = y-1" "y:= y-1. x′ = y" "substitution law" "x′ = y-1" == "no"
#guard step "(y:= y-1. x′ = y) ≡ y-1: nat ∧ x′ = y-1" "y:= y-1. x′ = y" "substitution law"
  "y-1: nat ∧ x′ = y-1" == "yes"

-- A domain the translation to Lean does not know is refused: `rat` used to be
-- taken without a word and read as the integers.
#guard (Proof.checkFile "state x: rat\n").toOption.isNone
#guard (Proof.checkFile "state x: int\nstate y: nat\nstate b: bin\n").toOption.isSome
-- The names of the new operators cannot name a state variable or a specification.
#guard (Proof.checkFile "state even: int\n").toOption.isNone
#guard (Proof.checkFile "state log, y: int\n").toOption.isNone
#guard (Proof.checkFile "state y: int\nspec even = y′ = y\n").toOption.isNone

-- The evaluator agrees with the laws on small integers, where it reads them.
#guard (Laws.power.filter fun l => l.name != "positive" && l.name != "odd positive").all
  (Law.holdsOnInts [-3, -2, -1, 0, 1, 2, 3, 4])

end Ampheck.Replay.Power
