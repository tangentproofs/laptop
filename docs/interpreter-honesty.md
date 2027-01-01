# Interpreter scope tracked from issue #28

The blueprint in `Aptop/Chapters/ProgrammingLanguage.lean` records these limits.
This work is partial: the list below distinguishes proof work from executable examples.

| Item | Current guarantee | Remaining work |
| --- | --- | --- |
| Parameters | Value parameters, with their interpreter proofs | Reference parameters and aliasing |
| Distribution weights | Support soundness, nonnegative weights and total mass at most one; book examples checked in the kernel | General agreement with the book’s weighted sums |
| Input | A supplied message prefix; empty input fails untimed and waits forever timed | Arrival times and waiting on a time script |
| Array state | Deterministic and timed deterministic interpreters agree with their function-state versions | Searching and distribution array interpreters; a proof connecting command-line initialization to its array |

These are separate obligations. A support theorem does not establish the weights,
and an interpreter equivalence starting from `toFun a` does not by itself justify
converting an arbitrary function state to `a`.
