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

end Ampheck.Replay.Rational
