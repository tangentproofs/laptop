import Ampheck.Lean
import Ampheck.Twins

/-!
# Tests: conditional laws and facts of the context, proved again in Lean

`context.calc` has one step for each kind of place a fact can come from, and for each
kind of place a step can be in. The command below fails if one cannot be replayed.
-/

ampheck_proofs "../Proofs/context.calc"
