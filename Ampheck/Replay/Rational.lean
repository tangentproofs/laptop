import Ampheck.Proof

namespace Ampheck.Replay.Rational

private def step (state a b : String) : Bool :=
  (Proof.checkFile (state ++ "\ntheorem t: (" ++ a ++ ") ≡ (" ++ b ++
    ")\n    " ++ a ++ "    arithmetic\n=   " ++ b ++ "\n")).toOption.isSome

-- Dense order cannot acquire the integer unit gap, including under shadowing.
#guard !step "state x, z: rat" "x < z" "x+1 ≤ z"
#guard step "state x, z: int" "x < z" "x+1 ≤ z"
#guard !step "state x: int" "∀x: rat· x < 1" "∀x: rat· x+1 ≤ 1"
#guard !step "state x: int" "∀x: rat· ¬(x < 1)" "∀x: rat· ¬(x+1 ≤ 1)"
#guard step "state x: rat" "∀x: int· x < 1" "∀x: int· x+1 ≤ 1"
#guard !step "state x: rat" "x/2 = x" "⊤"
#guard !step "state x, z: rat" "x/z = 1" "⊤"
#guard !step "state x: rat" "x div 2 = x div 2" "⊤"
#guard !step "state x: rat" "1 div x = 1 div x" "⊤"
#guard !(Proof.checkFile "state rat: int\n").toOption.isSome
#guard !(Proof.checkFile "state x: rat\nstate y: int\ntheorem t: x^x = 1\n    x^x = 1    arithmetic\n=   ⊤\n").toOption.isSome

-- An identifier without a declaration is an integer in every occurrence, so a
-- declaration is what takes the integer step away.
#guard step "" "(q/2 = q/2) ∧ q < 1" "(q/2 = q/2) ∧ q+1 ≤ 1"
#guard !step "state q: rat" "(q/2 = q/2) ∧ q < 1" "(q/2 = q/2) ∧ q+1 ≤ 1"
#guard !step "state q: rat" "q < 1 ∧ (q/2 = q/2)" "q+1 ≤ 1 ∧ (q/2 = q/2)"
#guard !step "state x: rat" "∀q: rat· q = x ∧ q < 1" "∀q: rat· q = x ∧ q+1 ≤ 1"
-- A final value has the domain of its variable, and so has a branch of an `if`.
#guard !step "state x: rat" "x′ < 1" "x′+1 ≤ 1"
#guard !step "state x: rat" "(if 0 < 1 then 1 else x fi) < 1" "(if 0 < 1 then 1 else x fi)+1 ≤ 1"

/-- Whether a line is accepted as one: a step by reflexivity on it. -/
private def said (state e : String) : Bool :=
  (Proof.checkFile (state ++ "\nlaws boolean\ntheorem t: ((" ++ e ++ ") ∧ (" ++ e ++ ")) ≡ (" ++ e ++
    ")\n    (" ++ e ++ ") ∧ (" ++ e ++ ")    idempotent\n=   " ++ e ++ "\n")).toOption.isSome

-- A comparison of rationals is a boolean, not a rational.
#guard said "state x: rat\nstate b: bool" "b:= x < 1"
#guard said "state x: rat\nstate i: int" "x:= i"
#guard !said "state x: rat\nstate i: int" "i:= x"
#guard !said "state x: rat\nstate i: int" "i:= 1/2"
#guard !said "state x: rat" "even x"
#guard !said "state x: rat" "x: nat"

-- A theorem about an undeclared identifier is about an integer. It is not a law of a
-- rational of the same name, declared later or bound.
private def unit : String :=
  "theorem unit: q < 1 ≡ q+1 ≤ 1\n    q < 1    arithmetic\n=   q+1 ≤ 1\n"
private def under (d : String) : String :=
  unit ++ "theorem t: (∀q: " ++ d ++ "· q < 1) ≡ (∀q: " ++ d ++ "· q+1 ≤ 1)\n    ∀q: " ++ d ++
    "· q < 1    unit\n=   ∀q: " ++ d ++ "· q+1 ≤ 1\n"
#guard (Proof.checkFile (unit ++ "state q: int\n")).toOption.isSome
#guard (Proof.checkFile (unit ++ "state q: rat\n")).toOption.isNone
#guard (Proof.checkFile (under "int")).toOption.isSome
#guard (Proof.checkFile (under "rat")).toOption.isNone

-- A specification and a line of a session are held to the same rule.
private def rat : Prog := { state := [("x", .var "rat"), ("i", .var "int")] }
#guard (rat.declareSpec [] "R" (.app .even (.var "x"))).toOption.isNone
#guard (rat.declareSpec [] "R" (.app .even (.var "i"))).toOption.isSome
-- Also when the specification comes before the declaration.
private def late (d : String) : Except String Prog := do
  (← ({} : Prog).declareSpec [] "R" (.app .even (.var "q"))).declareState [] [("q", .var d)]
#guard (late "int").toOption.isSome
#guard (late "rat").toOption.isNone
private def start (e : Expr) : Except String Doc :=
  ({ prog := rat } : Doc).step (.start .boolean .same e)
#guard (start (.app .even (.var "x"))).toOption.isNone
#guard ((start (.app .even (.var "i"))).bind (·.step (.direct .eq (.app .even (.var "x"))))).toOption.isNone
#guard ((start (.app .even (.var "i"))).bind (·.step (.direct .eq (.app .odd (.var "i"))))).toOption.isSome

end Ampheck.Replay.Rational
