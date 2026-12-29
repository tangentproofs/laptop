import Aptop.Examples.FastExp.Setup

namespace Aptop.Examples.FastExp.Step29
open Aptop.ProgramTheory Spec Aptop.ProgramTheory.FastExp

-- These functions count the ticks. They were written by hand from the program:
-- one function for each specification, one tick for each halving. No proof here
-- connects them to the refinements, so the table is a test and not a theorem.
mutual
/-- Time to run `P` from exponent `y`: one tick per halving. -/
def tP (y : ℕ) : ℕ := if Even y then tEven y else tOdd y
termination_by (y, 3)
def tEven (y : ℕ) : ℕ := if h : y = 0 then 0 else tEvenPos y (by omega)
termination_by (y, 1)
def tOdd (y : ℕ) : ℕ := if h : y = 0 then 0 else tEven (y - 1)
termination_by (y, 1)
def tEvenPos (y : ℕ) (h : 0 < y) : ℕ := 1 + tPos (y / 2)
termination_by (y, 0)
def tPos (y : ℕ) : ℕ := if h : 0 < y ∧ Even y then tEvenPos y h.1 else tOdd y
termination_by (y, 2)
end

-- Hehner's table on slide 52, y = 0 .. 18.
#guard (List.range 19).map tP =
  [0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4]

-- It is the floor of the binary logarithm wherever y > 0.
#guard (List.range 1000).all fun y => y = 0 || tP y = Nat.log 2 y

/-- Slide 55, the exact time. Stated here, tested above, not proved. -/
def TExact : Spec ES := fun s s' =>
  if s.y = 0 then s'.t = s.t else s'.t = s.t + (Nat.log 2 s.y : ℕ∞)

end Aptop.Examples.FastExp.Step29
