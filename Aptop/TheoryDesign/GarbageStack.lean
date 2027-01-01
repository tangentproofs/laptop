import Aptop.TheoryDesign.ProgramStack

/-!
# A weak stack that retains popped items as garbage

The implementation allowed by aPToP §7.1.3 keeps separate lists of live and
retired items. Popping moves an item to the garbage list; it does not restore
the implementer's state. `balance` compares only the live lists, so arbitrary
balanced blocks preserve the top while permitting garbage to accumulate.
-/

namespace Aptop.TheoryDesign.GarbageStack

open Aptop.ProgramTheory Aptop.ProgramTheory.Spec

universe u

/-- The implementer's live stack (top first) and items marked as garbage. -/
structure State (X : Type u) where
  live : List X
  garbage : List X

variable {X : Type u}

/-- Allocate a new live item, retaining all garbage. -/
def push (x : X) : Spec (State X) := fun s s' =>
  s' = ⟨x :: s.live, s.garbage⟩

/-- Mark the top item as garbage instead of discarding it. -/
def retire (s : State X) : State X :=
  match s.live with
  | [] => s
  | x :: xs => ⟨xs, x :: s.garbage⟩

/-- Popping changes the live/garbage boundary. -/
def pop : Spec (State X) := fun s s' => s' = retire s

/-- The user's top ignores items marked as garbage. -/
def top [Inhabited X] (s : State X) : X := s.live.headD default

/-- The auxiliary specification preserves live items, with no constraint on garbage. -/
def balance : Spec (State X) := fun s s' => s'.live = s.live

/-- This implementation satisfies all four axioms of the weak theory. -/
def theory (X : Type u) [Inhabited X] : WeakProgramStackTheory X (State X) where
  push := push
  pop := pop
  top := top
  balance := balance
  top_push x := by
    rintro s s' rfl
    rfl
  top_balance := by
    intro s s' h
    change s'.live = s.live at h
    simp only [top, h]
  balance_ok := by
    rintro s s' rfl
    rfl
  balance_push_pop x := by
    rintro s s' ⟨a, rfl, b, hb, rfl⟩
    change b.live = x :: s.live at hb
    change (retire b).live = s.live
    simp [retire, hb]

/-- A push followed by a pop retains the pushed item, now marked as garbage. -/
theorem push_pop_eq (x : X) :
    seq (push x) pop = fun s s' => s' = ⟨s.live, x :: s.garbage⟩ := by
  apply Spec.ext
  intro s s'
  constructor
  · rintro ⟨a, rfl, rfl⟩
    rfl
  · intro h
    exact ⟨_, rfl, h⟩

/-- The strong axiom fails: even on an empty stack, the implementer's state changes. -/
theorem not_strong (x : X) : ¬ Refines ok (seq (push x) pop) := by
  intro h
  have he := h ⟨[], []⟩ ⟨[], [x]⟩ ((push_pop_eq x ▸ Iff.rfl).mpr rfl)
  have hg := congrArg State.garbage he
  cases hg

end Aptop.TheoryDesign.GarbageStack
