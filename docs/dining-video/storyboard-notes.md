# Storyboard: dining philosophers, step by step

Source: Hehner, FMSD lecture 29, slides 48-65, and aPToP Section 8.1.2. Data: `hehner-dining.steps.json`.

## Layout

- **Left:** the program, in Hehner's notation, as our aPToP interpreter reads it.
- **Right, top:** the run. Show the philosophers and the chopsticks as a table with five seats, and the time.
- **Right, bottom:** "To prove". Ten rules open at s06. When Ampheck checks a rule, show the calculation, and then the rule fades out.
- No Lean on the screen.
- In s14 to s17, move the actions on the screen: one lane for each action that runs at the same time. The time is the number of columns: 12, 11, 7, 6, 4.

## The contrast to call out

There is no mutex, no semaphore and no lock in any program here. The textbook puts all five in parallel, and then repairs that with locks. Hehner starts with one at a time, and puts two actions in parallel only when neither one assigns a variable that the other one uses. Then there is nothing to protect.

## The steps

<!-- steps -->

## What is proved, and what was only run

Checked by Ampheck, for every pair that Hehner's rule allows:

<!-- counts -->

- Each calculation starts at `A. B` and ends at the final value of each variable. `B. A` ends at the same line. That line is `P ∧ Q`, which is how Section 8.0 defines `A || B`. Ampheck has no `||` yet (#71), so this last reading is by us, not by Ampheck.
- The calculations in s03 and s07 to s13 are also proved in Lean, in `Aptop/Examples/Dining/Calc.lean`. The other pairs of the sweep are checked by Ampheck only.
- For any `think` and `eat`, and for all `i` and `j`, Lean proves that the two orders are equal: `Aptop/Concurrency/DiningPhilosophers.lean`. There, `think i` and `eat i` change one variable `mind i`.
- No deadlock: Ampheck checks that `P 0` has a final state from every state. The last line is `⊥: bin ∧ ⊥: bin`, "`⊥` is a binary value", and Ampheck has no law for that yet (#73). Lean proves the claim for each philosopher (`implementable_Pi`). That a transformation adds no deadlock is then an argument, not one theorem: each transformation gives an equal program.
- s14 to s17 were changed by hand, with the rules. No tool made or checked these changes. The runs have the same final state as s06.
- The time comes from `tick`, one for each action. Hehner gives no times here. It shows what runs concurrently, and nothing more.

## What the machine catches

- **Two hands, one array.** `up 0 || up 1` assigns two items of one array. The interpreter refused this before this work, because it saw one variable. Now it compares items, while it runs: `chopstick 0` and `chopstick 1` are different, and `up 1 || up 1` is refused.
- **No real threads.** The interpreter runs one side and then the other. Each side has its own copy of the state. After that, each side gives the items that it assigned. With real threads the same method works, because the two sides share nothing that is written. Say this if the video talks about threads.
- **`||` alone is not enough.** `eat 0 || up 1` is a legal `||`: only one side assigns `chopstick 1`, and the other side sees the old value. But it is not equal to `up 1. eat 0`. So the condition `i⊕1⧧j` belongs to the transformation. The last two runs in s12 show why.
- **`i⧧j` for thinking.** Slide 59 gives no condition for `think i || think j`. With `i=j` both sides assign the same variable, so we add `i⧧j`.
- **Neighbors who eat.** Slide 65 does not let neighbors eat at the same time. Our `eat` only reads the chopsticks, and then `eat 0. eat 1` is equal to `eat 1. eat 0`. Hehner's condition is needed when eating changes a chopstick, and he leaves `eat` open. In the program, neighbors cannot get to that point anyway, because a chopstick must go down before it goes up again.

## Left open on purpose

Hehner writes `eat i = (uses chopstick i and chopstick(i⊕1))` and `think i = (does not use any chopstick)`. He says that he does not quite know what to write for them. All that matters is which variables they use. An interpreter needs a body, so ours count thoughts and meals. Say on screen that these are stand-ins.

He also leaves the choice of the next philosopher open. That no one starves cannot be observed at any time, so he calls it a worthless requirement.

## Not exactly as on the slides

- `P i` is written `P(i)`, and `i⊕1` is written `(i+1) mod 5` (#76).
- `life` goes on forever. Ours stops after a number of rounds, so that it has a final state to print.
- `i = 0` in a run is the parameter `i`, outside its scope.

## Gaps, and their issues

| Gap | Issue |
| --- | --- |
| Ampheck has no concurrent composition | #71 |
| Ampheck has no arrays and no unknown functions, so each pair is one calculation | #72 |
| Ampheck has no law for `⊥: bin`, and no Lean translation of `∃` over `bin` | #73 |
| Ampheck needs much time when the state has many variables, so each calculation has only those that it uses | #74 |
| The interpreter cannot leave `think` and `eat` open | #75 |
| The interpreter does not read `P i` as a call, or `⊕` | #76 |
| Two processes that assign items of one array do not work with `--b4` or in a network | #77 |
