import Aptop.ProgramTheory.FastExp

/-!
# Fast exponentiation, replayed step by step: shared setup

The files `StepNN.lean` next to this one replay the development of Hehner's
lecture 12 (slides 1-56) in the order of the slides. The finished proofs are in
`Aptop.ProgramTheory.FastExp`; nothing here restates them.

A *refinement* of a specification `S` is a body together with a proof that `S`
is refined by it. So a step file has two kinds of open obligation, and Lean
prints a goal for each:

* `⊢ Refinement S`: `S` is still a problem. No body has been chosen yet.
* any other goal: a body has been chosen, and this part of its proof is open.

What this does not claim: `Refinement S` is always inhabited (by `S` itself, as
a program that only calls itself), so closing such a goal says that a *correct*
body was written, not that it is executable or that it terminates. Hehner's
answer to termination is the time variable, slides 51-56.

The step files contain `sorry` on purpose and are not imported by `Aptop`, so
the default build does not see them.
-/

namespace Aptop.Examples.FastExp

open Aptop.ProgramTheory Spec Aptop.ProgramTheory.FastExp

@[inherit_doc Spec.Refines] scoped infix:20 " ⇐ " => Spec.Refines
@[inherit_doc Spec.seq] scoped infixr:30 " ;; " => Spec.seq

/-- A chosen body for `S`, and the proof that it refines `S`. -/
structure Refinement (S : Spec ES) where
  /-- The right side of the refinement. -/
  body : Spec ES
  /-- `S ⇐ body`. -/
  proof : S ⇐ body

/-- `y>0 ⇒ z′ = z×x^y`. -/
abbrev PosP : Spec ES := guard (fun s => 0 < s.y) P
/-- `even y ⇒ z′ = z×x^y`. -/
abbrev EvenP : Spec ES := guard (fun s => Even s.y) P
/-- `odd y ⇒ z′ = z×x^y`. -/
abbrev OddP : Spec ES := guard (fun s => Odd s.y) P
/-- `even y ∧ y>0 ⇒ z′ = z×x^y`. -/
abbrev EvenPosP : Spec ES := guard (fun s => Even s.y ∧ 0 < s.y) P

/-- `y>0 ⇒ T`. -/
abbrev PosT : Spec ES := guard (fun s => 0 < s.y) T
/-- `even y ⇒ T`. -/
abbrev EvenT : Spec ES := guard (fun s => Even s.y) T
/-- `odd y ⇒ T`. -/
abbrev OddT : Spec ES := guard (fun s => Odd s.y) T
/-- `even y ∧ y>0 ⇒ T`. -/
abbrev EvenPosT : Spec ES := guard (fun s => Even s.y ∧ 0 < s.y) T

end Aptop.Examples.FastExp
