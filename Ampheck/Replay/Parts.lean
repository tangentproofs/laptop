import Ampheck.Twins

/-!
# Tests: refinement by parts, and files that extend two files

The laws `refinement by parts` and the rule `assignment by parts`: what they write, and
what they refuse. `Ampheck.Proofs.FastExp` uses them for a whole program.
-/

namespace Ampheck.Replay.Parts

/-- What is declared before each step below. `A` and `B` are any two specifications. -/
def head : String :=
  "state x: int\nstate y: nat\nlaws boolean refinement\nspec A = x′ = x\nspec B = y′ = y\nspec C = x′ = y\n"

/-- Whether the kernel checks the step from `a` to `b`, with nothing left open. -/
def step (a hint op b : String) : Bool :=
  let claim := if op == "=" then s!"({a}) ≡ ({b})" else s!"({a}) ⟸ ({b})"
  match Proof.checkFile s!"{head}theorem t: {claim}\n    {a}    {hint}\n{op}   {b}\n" with
  | .error _ => false
  | .ok cs => cs.all fun c => c.steps.all fun s => match s with | .law .. => true | _ => false

/-- Whether the kernel refuses the step, though it can read both lines. -/
def refused (a hint op b : String) : Bool :=
  (Parser.expr a).toOption.isSome && (Parser.expr b).toOption.isSome && !step a hint op b

-- The example of the issue, and back.
#guard step "x:= y. A ∧ B" "assignment by parts" "=" "(x:= y. A) ∧ (x:= y. B)"
#guard step "(x:= y. A) ∧ (x:= y. B)" "assignment by parts" "=" "x:= y. A ∧ B"
-- A run of assignments, in one step.
#guard step "x:= y. y:= y–1. A ∧ B" "assignment by parts" "=" "(x:= y. y:= y–1. A) ∧ (x:= y. y:= y–1. B)"
#guard step "(x:= y. y:= y–1. A) ∧ (x:= y. y:= y–1. B)" "assignment by parts" "=" "x:= y. y:= y–1. A ∧ B"
-- Only the assignments that both parts begin with are shared.
#guard step "(x:= y. y:= 1. A) ∧ (x:= y. y:= 2. B)" "assignment by parts" "=" "x:= y. (y:= 1. A) ∧ (y:= 2. B)"
-- Something is left of each part, also when a part is assignments only.
#guard step "(x:= y. y:= 1) ∧ (x:= y. y:= 1)" "assignment by parts" "=" "x:= y. (y:= 1) ∧ (y:= 1)"
-- A longer conjunction can be cut in each place.
#guard step "x:= y. A ∧ B ∧ C" "assignment by parts" "=" "(x:= y. A) ∧ (x:= y. B ∧ C)"
#guard step "x:= y. A ∧ B ∧ C" "assignment by parts" "=" "(x:= y. A ∧ B) ∧ (x:= y. C)"

-- A specification in the place of the assignment may have many final states, so the
-- parts may not agree on one: only `⇒` holds, and the rule is refused.
#guard refused "A. B ∧ C" "assignment by parts" "=" "(A. B) ∧ (A. C)"
#guard refused "x:= y. A. B ∧ C" "assignment by parts" "=" "(x:= y. A. B) ∧ (x:= y. A. C)"
#guard refused "(A. B) ∧ (A. C)" "assignment by parts" "=" "A. B ∧ C"
-- An implicit assignment can have many outcomes: `x:= x′` leaves x unconstrained.
-- Its two copies can choose 0 and 1 separately, while their conjunction cannot.
#guard refused "x:= x′. x = 0 ∧ x = 1" "assignment by parts" "="
  "(x:= x′. x = 0) ∧ (x:= x′. x = 1)"
#guard refused "(x:= x′. x = 0) ∧ (x:= x′. x = 1)" "assignment by parts" "="
  "x:= x′. x = 0 ∧ x = 1"
-- A poststate dependency inside a value's condition is not deterministic either.
#guard refused "x:= if x′ = 0 then 0 else 1 fi. A ∧ B" "assignment by parts" "="
  "(x:= if x′ = 0 then 0 else 1 fi. A) ∧ (x:= if x′ = 0 then 0 else 1 fi. B)"
-- Named specifications can hide poststate dependencies in a value's condition.
#guard refused "x:= if A then 0 else 1 fi. A ∧ B" "assignment by parts" "="
  "(x:= if A then 0 else 1 fi. A) ∧ (x:= if A then 0 else 1 fi. B)"
-- An ordinary condition on the initial state still determines one outcome.
#guard step "x:= if x = 0 then 0 else 1 fi. A ∧ B" "assignment by parts" "="
  "(x:= if x = 0 then 0 else 1 fi. A) ∧ (x:= if x = 0 then 0 else 1 fi. B)"
-- Different assignments are not shared, and a disjunction is not two parts.
#guard refused "(x:= 1. A) ∧ (x:= 2. B)" "assignment by parts" "=" "x:= 1. A ∧ B"
#guard refused "(x:= y. A) ∧ (y:= x. B)" "assignment by parts" "=" "x:= y. A ∧ B"
#guard refused "x:= y. A ∨ B" "assignment by parts" "=" "(x:= y. A) ∧ (x:= y. B)"
-- A rational is not a value for an integer variable, and is one for a rational variable.
#guard (Prog.byParts { state := [("x", .var "int"), ("q", .var "rat")] } []
  (((Parser.expr "x:= q/2. A ∧ B").toOption).getD (.var "ok"))).isEmpty
#guard (Prog.byParts { state := [("x", .var "int"), ("q", .var "rat")] } []
  (((Parser.expr "q:= q/2. A ∧ B").toOption).getD (.var "ok"))).length == 1
-- Only a state variable is assigned.
#guard refused "w:= y. A ∧ B" "assignment by parts" "=" "(w:= y. A) ∧ (w:= y. B)"

-- Refinement by parts: two refinements prove the joined one, and not the other way.
#guard step "A ∧ B ⇐ B ∧ C" "refinement by parts" "⇐" "(A ⇐ B) ∧ (B ⇐ C)"
#guard step "A ∧ B ⇐ if x = 0 then A ∧ C else B ∧ C fi" "refinement by parts" "⇐"
  "(A ⇐ if x = 0 then A else B fi) ∧ (B ⇐ if x = 0 then C else C fi)"
#guard refused "A ∧ B ⇐ B ∧ C" "refinement by parts" "=" "(A ⇐ B) ∧ (B ⇐ C)"
#guard refused "A ∧ B ⇐ B ∧ C" "refinement by parts" "⇐" "(A ⇐ B) ∧ (A ⇐ C)"
#guard refused "A ∧ B ⇐ if x = 0 then A ∧ C else B ∧ C fi" "refinement by parts" "⇐"
  "(A ⇐ if x = 0 then A else B fi) ∧ (B ⇐ if y = 0 then C else C fi)"

/-! ### Extending two files -/

/-- What is in force at the end of a file. -/
def ctx (text : String) : Ctx := ((Proof.file {} text).toOption.map (·.cx)).getD {}

/-- Whether two files can be extended together, and what is then in force. -/
def merged (a b : String) : Option Ctx := ((ctx a).merge (ctx b)).toOption

-- One state, and each shared law and specification once.
#guard (merged "state x: int\nlaws boolean\nspec A = x′ = x\n" "state x: int\nlaws boolean\nspec A = x′ = x\nspec B = x = 0\n").map
  (fun c => (c.prog.state.length, c.prog.specs.map (·.1), c.laws == Laws.boolean)) == some (1, ["A", "B"], true)
-- The first file extended is merged with nothing.
#guard ((({} : Ctx).merge (ctx "state x: int\nspec A = x′ = x\n")).toOption.map (·.prog)) ==
  some (ctx "state x: int\nspec A = x′ = x\n").prog
-- Another state, another domain or another order is another meaning of `ok`.
#guard (merged "state x: int\n" "state x, y: int\n").isNone
#guard (merged "state x: int\n" "state x: nat\n").isNone
-- A file of laws is about no state, unless a law is written in programming notation.
#guard (merged "laws boolean\n" "state x: int\n").map (·.prog.state.length) == some 1
#guard (merged "state x: int\n" "laws boolean\n").map (·.prog.state.length) == some 1
#guard (merged "law l: ∀a· a ∧ ok ⇒ a\n" "state x: int\n").isNone
#guard (merged "state x: int\n" "law l: ∀a· a ∧ ok ⇒ a\n").isNone
#guard (merged "theorem l: ok ⇒ ok\n" "state x: int\n").isNone
-- Without `∀`, each identifier of a law is a law variable, so this `ok` is any boolean.
#guard (merged "law l: ok ⇒ ok\n" "state x: int\n").isSome
-- A law that uses a name without a declaration is about an integer, not a rational.
#guard (merged "theorem l: x–x = 0\n    x–x    arithmetic\n=   0\n" "state x: int\n").isSome
#guard (merged "theorem l: x–x = 0\n    x–x    arithmetic\n=   0\n" "state x: rat\n").isNone
#guard (merged "state x: rat\n" "theorem l: x–x = 0\n    x–x    arithmetic\n=   0\n").isNone
-- A specification that one file refined is not owed because the other file has it too.
#guard ((({ inherited := ["A", "B"], refined := ["A"] } : Ctx).merge { inherited := ["A", "B"] }).toOption.map
  (·.inherited)) == some ["B"]
#guard ((({ inherited := ["A", "B"] } : Ctx).merge { inherited := ["A", "B"], refined := ["A"] }).toOption.map
  (·.inherited)) == some ["B"]
-- One name, two meanings.
#guard (merged "state x: int\nspec A = x′ = x\n" "state x: int\nspec A = x′ = 0\n").isNone
-- A name that is a specification in one file and an identifier in the other.
#guard (merged "state x: int\nlaw l: ∀a· a ∧ A ⇒ a\n" "state x: int\nspec A = x′ = 0\n").isNone
#guard (merged "state x: int\nspec A = x′ = 0\n" "state x: int\nlaw l: ∀a· a ∧ A ⇒ a\n").isNone

end Ampheck.Replay.Parts

/-! ### The same steps, proved again in Lean -/

namespace Ampheck.Replay.PartsLean
ampheck_proofs "../Proofs/parts.calc"
end Ampheck.Replay.PartsLean
