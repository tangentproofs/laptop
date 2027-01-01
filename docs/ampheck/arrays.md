# Ampheck arrays and function application

Issue #72 adds application of unknown functions, list indexing, and functional
updates. An indexed assignment `A i:= e` means `A:= i→e | A`.

The update must preserve every other entry: if `i ⧧ j`, then
`(i→e | A) j = A j`. This condition is required; it must not be dropped from a
calculation or a generated Lean theorem.

Implementation and verification are in progress. The existing dining philosophers
calculations check the five named chopsticks pair by pair; this document does
not claim that those calculations already prove a rule for arbitrary indices.
