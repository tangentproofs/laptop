# Fast exponentiation in aPToP: the files for the video

- `hehner-fast-exp.steps.json`: the steps, format `minavo-lean-steps/1`. This is what the video uses.
- `aptop/sNN.aptop`: the program of each step. `aptop/sNN.run`: its transcript.
- `storyboard.md`: the beats, and the limits to state.
- `interpreter-gaps.md`: what the interpreter cannot say yet.
- `narration.json`: titles, slides, spoken text and durations. Edit this file by hand.
- `ampheck-note.md`: why Ampheck cannot check this example.

## Run a step

    lake build interp
    lake exe interp --x=2 --y=10 docs/fastexp-video/aptop/s26.aptop

In a transcript, `interp` is `lake exe interp`, and the program is in the current folder.

## The JSON

In each step, `code` is the program, `run` is the transcript, `holes` is what is still to be refined,
and `goals` is what is still to be proved. `line` and `col` point into `code`. The `text` of a hole or a
goal is in Hehner's notation. `lean` keeps the text that Lean printed for it, with its place in
`lean_file`. Do not show `lean` in the video.

## Make the files again

    lake build Aptop.Examples.FastExp.Setup interp
    python3 scripts/fastexp_steps.py            # or --check, to compare only
    python3 scripts/test_fastexp_steps.py       # no Lean; CI runs this

`scripts/hehner.py` translates the refinements and the goals from Lean. It refuses text that it does not
know. The script also refuses a run whose answer is not `x^y`, or whose time is not the floor of `log y`.
