import Ampheck.Lean
import Ampheck.Twins

/-!
# Tests: the domain `bin`

`bin.calc` has one theorem for each kind of binary expression and for each rule that
meets a quantifier over `bin`. The command below proves each one again in Lean. The
checks after it are the steps that the kernel must refuse.
-/

namespace Ampheck.Replay.Bin

ampheck_proofs "../Proofs/bin.calc"

-- The Lean theorem quantifies over the propositions, and says what the claim says.
example (_c d f : Prop) (n m : Int) (hm : 0 ≤ m) :
    ∃ c' d' : Prop, ∃ n' m' : Int, 0 ≤ m' ∧ ∃ f' : Prop,
      (((c' = False ∧ d' = d) ∧ n' = n) ∧ m' = m) ∧ f' = f := by
  apply assignment_has_a_final_state <;> assumption

/-- Whether the kernel takes the step from `a` to `b` by the rule `hint`. -/
def takes (a hint b : String) : Bool :=
  (Proof.checkFile ("state c: bin\nstate n: int\nstate m: nat\nstate r: rat\nlaws boolean\ntheorem t: (" ++ a
    ++ ") ≡ (" ++ b ++ ")\n    " ++ a ++ "    " ++ hint ++ "\n=   " ++ b ++ "\n")).toOption.any
    fun cs => cs.all fun c => c.steps.all fun s => match s with | .law .. => true | _ => false

#guard takes "⊥: bin" "domain" "⊤"
#guard takes "⊥: bool" "domain" "⊤"
#guard takes "¬c: bin" "domain" "¬⊤"
-- A number is not a binary value, and a binary value is not a number.
#guard !takes "0: bin" "domain" "⊤"
#guard !takes "n: bin" "domain" "⊤"
#guard !takes "(n + 1): bin" "domain" "⊤"
#guard takes "r: rat" "domain" "⊤"
#guard !takes "r: bin" "domain" "⊤"
#guard !takes "(r / 2): bin" "domain" "⊤"
#guard !takes "⊥: nat" "domain" "⊤"
#guard !takes "⊥: int" "domain" "⊤"
#guard !takes "c: int" "domain" "⊤"
-- Nothing is said of a name that is not declared, or of a domain that is not known.
#guard !takes "p: bin" "domain" "⊤"
#guard !takes "⊥: p" "domain" "⊤"
-- Both branches of an `if` must be binary.
#guard takes "(if c then ⊥ else c fi): bin" "domain" "⊤"
#guard !takes "(if c then ⊥ else n fi): bin" "domain" "⊤"
#guard !takes "(if c then p else ⊥ fi): bin" "domain" "⊤"
-- The innermost quantifier gives the domain.
#guard takes "∀n: bin· n: bin" "domain" "∀n: bin· ⊤"
#guard !takes "∀c: int· c: bin" "domain" "∀c: int· ⊤"
#guard !takes "∀c: bin· ∃c: int· c: bin" "domain" "∀c: bin· ∃c: int· ⊤"
#guard takes "∀c: int· ∃c: bin· c: bin" "domain" "∀c: int· ∃c: bin· ⊤"
-- A quantifier can bind the name of a domain, which is then not the domain.
#guard !takes "∀x: p· ∀p: nat· x: p" "domain" "∀x: p· ∀p: nat· ⊤"
#guard !takes "∀bin: int· ⊥: bin" "domain" "∀bin: int· ⊤"
#guard !takes "∀bin: int· c: bin" "domain" "∀bin: int· ⊤"
-- The rule does not turn a false membership into `⊥` either.
#guard !takes "0: bin" "domain" "⊥"
-- A quantifier that is not vacuous stays.
#guard !takes "∃b: bin· b" "vacuous quantifier" "b"

/-- Whether `e` has a translation to Lean, where `c` is binary, `n` is an integer and `r` is
a rational. -/
def translates (e : String) : Lean.Elab.Command.CommandElabM Bool := do
  match Parser.expr e with
  | .error m => throwError "{m}"
  | .ok e =>
      try
        let _ ← ToLean.term { env := [("c", .boolean), ("n", .number), ("r", .rational)], prog := {} } .boolean e
        return true
      catch _ => return false

-- `n: bin` is false for a number `n`, so the translation refuses it: it must not be `True`.
run_cmd do
  for e in ["c: bin", "⊥: bool", "(if c then c else ⊥ fi): bin", "∃b: bin· b: bin"] do
    unless ← translates e do throwError "no translation of {e}"
  for e in ["n: bin", "0: bin", "r: bin", "(r / 2): bin", "(if c then n else n fi): bin", "(if c then ⊥ else n fi): bin",
      "∃b: int· b: bin", "⊥: p"] do
    if ← translates e then throwError "{e} has a translation"

end Ampheck.Replay.Bin
