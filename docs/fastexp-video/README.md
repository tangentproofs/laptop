# Fast exponentiation in aPToP: the files for the video

- `hehner-fast-exp.steps.json`: the steps, format `minavo-lean-steps/1`. This is what the video uses.
- `aptop/sNN.aptop`: the program of each step. `aptop/sNN.run`: its transcript.
- `storyboard.md`: the beats, and the limits to state.
- `interpreter-gaps.md`: what the interpreter cannot say yet.
- `narration.json`: titles, slides, spoken text and durations. Edit this file by hand.
- `aptop/s34.b4`: the b4 code of the last program, as the compiler made it.
- `../../Ampheck/Proofs/fastexp.calc`, `fastexp-time.calc` and `fastexp-both.calc`: the calculations. `ampheck-note.md`: what Ampheck got for them, and what it still cannot do.

## Run a step

    lake build interp
    lake exe interp --x=2 --y=10 docs/fastexp-video/aptop/s26.aptop
    lake exe interp --b4 --x=2 --y=10 docs/fastexp-video/aptop/s34.aptop        # on the b4 machine
    lake exe interp --b4-code --x=2 --y=10 docs/fastexp-video/aptop/s34.aptop   # print the b4 code
    lake exe ampheck --check=Ampheck/Proofs/fastexp.calc                        # check the proofs

In a transcript, `interp` is `lake exe interp`, and the program is in the current folder.

## The JSON

In each step, `code` is the program and `run` is the transcript. `line` and `col` point into `code`.

- `holes`: what is still to be refined.
- `goals`: what is still to be proved. `text` is the start of the Ampheck calculation, as far as this step
  has come: `lines` is [lines shown, all lines]. `statement` is what the calculation proves.
- `proofs`: the calculations that this step completes, whole. `checked` is Ampheck's answer.
- `lean`: the goals that Lean printed for the item, with their place in `lean_file`. Do not show it.

In s35 and s36, `code` is the b4 code and `lean_file` is null.

## Make the files again

    lake build Aptop.Examples.FastExp.Setup interp ampheck
    python3 scripts/fastexp_steps.py            # or --check, to compare only
    python3 scripts/test_fastexp_steps.py       # needs no build; CI runs this

`scripts/hehner.py` translates the refinements from Lean. It refuses text that it does not know.
`scripts/calculations.py` finds the calculation that proves each refinement. It stops if there is none, if
a name means something else there, or if Ampheck did not check each step by a law. The script also refuses
a run whose answer is not `x^y`, or whose time is not the floor of `log y`, and a run on b4 that does not
agree with the interpreter.
