# What the interpreter cannot say about fast exponentiation

Tested with `lake exe interp` on 2026-12-29. "Slide" is Hehner's text in FMSD lecture 12, slides 1-56.

| Slide | In the interpreter | State |
| --- | --- | --- |
| `even y`, `odd y` | the same | Added for this video. It means `y mod 2 = 0` and `y mod 2 = 1`. If a program uses the word anywhere as a name, it is that name in the whole program. |
| `x^y` | the same | It worked before. The solution does not use it. It only stands in for a specification that has no refinement yet. |
| `z×x`, `x:= x×x`, `ok`, `if ... then ... else ... fi` | the same | Works. |
| `t:= t+1` | the same | Works. Here `t` is a normal variable that starts at 0. The interpreter's own clock is `tick` with `--timed`. For every run with `t`, the script also runs the program with `tick`, and the two times must agree. |
| `y:= y/2` | `y:= y div 2` | `/` works too: it is exact, so half of an even `y` is an integer ([issue #70](https://github.com/tangentproofs/laptop/issues/70)). The programs still say `div`, as on b4 `/` always gives a real. |
| `log y`, `floor` | the same | Works. `log y` is a rounded number, and `floor (log y)` is exact. The program of s29 uses it. The interpreter got them in [issue #68](https://github.com/tangentproofs/laptop/issues/68). |
| `y>0 ⇒ z′ = z×x^y` as the left side of a refinement or as a call | a name, such as `PosP` | Gap: primes and specifications are not read. A comment above each refinement says what the name means. [Issue #69](https://github.com/tangentproofs/laptop/issues/69). |
| a specification with no refinement yet | `P ⇐ z:= z×x^y   -- NOT REFINED YET` | The same gap. The interpreter cannot run or report an open specification, so a stand-in runs. |
| rational `x`, `z` | the same | Works. Rationals are exact, and print as fractions: `1.5` is `3/2`. Only on b4 a number that is not an integer is a rounded real. [Issue #70](https://github.com/tangentproofs/laptop/issues/70). |

The web interpreter (`interp-web/`) runs the same program, so it has the same gaps. All 133 runs in
`aptop/*.run` were also sent to a local copy of it, and the answers were the same.
