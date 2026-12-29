<!-- Made by scripts/dining_steps.py from storyboard-notes.md. Do not edit. -->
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

Length: 366 seconds (6.1 minutes), 19 steps.

### s01: Five philosophers, five chopsticks (slide 48, 24 s)

Five philosophers sit around a table, with one chopstick between each two of them. To eat, a philosopher needs both chopsticks. All five chopsticks are one array. Here philosopher zero thinks, picks up two chopsticks, eats once, and puts them down.

Program (s01.aptop, after the definitions):

```
chopstick:= [⊥;⊥;⊥;⊥;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
P(0)
```

Run:

```
$ interp --timed s01.aptop
i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [1; 0; 0; 0; 0], meals = [1; 0; 0; 0; 0], time = 6
```

To prove: nothing open.

### s02: The textbook solution (slides 49-53, 22 s)

This is the usual solution in an operating systems textbook: all five live concurrently. Circle plus is addition modulo five. We give it to the interpreter, and it refuses. Two processes assign the same chopstick.

Program (s02.aptop, after the definitions):

```
chopstick:= [⊥;⊥;⊥;⊥;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
P(0) || P(1) || P(2) || P(3) || P(4)
```

Run:

```
$ interp --timed s02.aptop
interp: both processes of a || assign chopstick 4
```

To prove: nothing open.

### s03: It is just plain wrong (slide 54, 27 s)

Neighbors share a chopstick, and both assign it. If one picks it up and the other puts it down, the order decides the result. So they cannot be in parallel. The textbook repairs this with semaphores, and then with a cure for deadlock. Hehner says: it is easier to just not make the mistake.

Program (s03.aptop, after the definitions):

```
chopstick:= [⊥;⊥;⊥;⊥;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
if order=1 then up(1). down(1)
else if order=2 then down(1). up(1)
else up(1) || down(1) fi fi
```

Run:

```
$ interp --timed --order=1 s03.aptop
order = 1, i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [0; 0; 0; 0; 0], time = 2
$ interp --timed --order=2 s03.aptop
order = 2, i = 0, chopstick = [⊥; ⊤; ⊥; ⊥; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [0; 0; 0; 0; 0], time = 2
$ interp --timed --order=3 s03.aptop
interp: both processes of a || assign chopstick 1
```

Ampheck, the order decides the result:

```
state chopstick1: bin
laws boolean

theorem up one then down one: (chopstick1:= ⊤. chopstick1:= ⊥) ≡ (chopstick1′ = ⊥)
    chopstick1:= ⊤. chopstick1:= ⊥          assignment
=   chopstick1:= ⊤. (chopstick1′ = ⊥)          substitution law
=   chopstick1′ = ⊥

theorem down one then up one: (chopstick1:= ⊥. chopstick1:= ⊤) ≡ (chopstick1′ = ⊤)
    chopstick1:= ⊥. chopstick1:= ⊤          assignment
=   chopstick1:= ⊥. (chopstick1′ = ⊤)          substitution law
=   chopstick1′ = ⊤
```

To prove: nothing open.

### s04: One at a time (slides 55-57, 22 s)

Start again, with no concurrency. Choose any one philosopher, let that one think and eat, and repeat. Hehner's life goes on forever; ours stops after a number of rounds. With one round, there are five possible results.

Program (s04.aptop, after the definitions):

```
chopstick:= [⊥;⊥;⊥;⊥;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
life
```

Run:

```
$ interp --timed --all --rounds=1 s04.aptop
rounds = 0, i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [1; 0; 0; 0; 0], meals = [1; 0; 0; 0; 0], time = 6
rounds = 0, i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [0; 1; 0; 0; 0], meals = [0; 1; 0; 0; 0], time = 6
rounds = 0, i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [0; 0; 1; 0; 0], meals = [0; 0; 1; 0; 0], time = 6
rounds = 0, i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [0; 0; 0; 1; 0], meals = [0; 0; 0; 1; 0], time = 6
rounds = 0, i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [0; 0; 0; 0; 1], meals = [0; 0; 0; 0; 1], time = 6
```

To prove: nothing open.

### s05: Who is next? (slide 56, 14 s)

Hehner leaves the choice open, and says that we could make it with probabilities. That is one way to refine the disjunction. Each philosopher has a chance of one in five.

Program (s05.aptop, after the definitions):

```
chopstick:= [⊥;⊥;⊥;⊥;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
who:= rand 5. P(who)
```

Run:

```
$ interp --dist s05.aptop
1/5: i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [1; 0; 0; 0; 0], meals = [1; 0; 0; 0; 0], who = 0
1/5: i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [0; 1; 0; 0; 0], meals = [0; 1; 0; 0; 0], who = 1
1/5: i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [0; 0; 1; 0; 0], meals = [0; 0; 1; 0; 0], who = 2
1/5: i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [0; 0; 0; 1; 0], meals = [0; 0; 0; 1; 0], who = 3
1/5: i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [0; 0; 0; 0; 1], meals = [0; 0; 0; 0; 1], who = 4
```

To prove: nothing open.

### s06: What the clever compiler sees (slide 58, 26 s)

Now we want concurrency, but only where it changes nothing. The rule is simple: two actions can be concurrent if neither one assigns a variable that the other one uses. A compiler can see ten such facts. We will check each one. Our example is philosopher zero and then philosopher two. It takes time twelve.

Program (s06.aptop, after the definitions):

```
chopstick:= [⊥;⊥;⊥;⊥;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
P(0). P(2)
```

Run:

```
$ interp --timed s06.aptop
i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [1; 0; 1; 0; 0], meals = [1; 0; 1; 0; 0], time = 12
```

To prove: think-think, think-up, think-down, think-eat, up-up, up-down, down-down, eat-up, eat-down, eat-eat, deadlock.

### s07: Any two can think at the same time (slide 59, 15 s)

Any two philosophers can think at the same time. They think their own thoughts. The result is the same, and the time goes from two to one.

Program (s07.aptop, after the definitions):

```
chopstick:= [⊥;⊥;⊥;⊥;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
if order=1 then think(0). think(2)
else think(0) || think(2) fi
```

Run:

```
$ interp --timed --order=1 s07.aptop
order = 1, i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [1; 0; 1; 0; 0], meals = [0; 0; 0; 0; 0], time = 2
$ interp --timed --order=2 s07.aptop
order = 2, i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [1; 0; 1; 0; 0], meals = [0; 0; 0; 0; 0], time = 1
```

Ampheck, `(think i. think j) = (think i || think j)` if i⧧j:

```
state thoughts0, thoughts2: int
laws boolean

theorem think zero then think two: (thoughts0:= thoughts0 + 1. thoughts2:= thoughts2 + 1) ≡ (thoughts0′ = thoughts0 + 1 ∧ thoughts2′ = thoughts2 + 1)
    thoughts0:= thoughts0 + 1. thoughts2:= thoughts2 + 1          assignment
=   thoughts0:= thoughts0 + 1. (thoughts0′ = thoughts0 ∧ thoughts2′ = thoughts2 + 1)          substitution law
=   thoughts0′ = thoughts0 + 1 ∧ thoughts2′ = thoughts2 + 1

theorem think two then think zero: (thoughts2:= thoughts2 + 1. thoughts0:= thoughts0 + 1) ≡ (thoughts0′ = thoughts0 + 1 ∧ thoughts2′ = thoughts2 + 1)
    thoughts2:= thoughts2 + 1. thoughts0:= thoughts0 + 1          assignment
=   thoughts2:= thoughts2 + 1. (thoughts0′ = thoughts0 + 1 ∧ thoughts2′ = thoughts2)          substitution law
=   thoughts0′ = thoughts0 + 1 ∧ thoughts2′ = thoughts2 + 1
```

To prove: think-up, think-down, think-eat, up-up, up-down, down-down, eat-up, eat-down, eat-eat, deadlock.

### s08: Thinking uses no chopstick (slide 60, 20 s)

Thinking uses no chopstick. So it can happen at the same time as picking up, putting down, or eating. These rules work in both orders, so an action can also move past another one.

Program (s08.aptop, after the definitions):

```
chopstick:= [⊥;⊥;⊤;⊤;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
if order=1 then think(0). up(1)
else if order=2 then up(1). think(0)
else if order=3 then think(0) || up(1)
else if order=4 then think(0). down(2)
else if order=5 then down(2). think(0)
else if order=6 then think(0) || down(2)
else if order=7 then think(0). eat(2)
else if order=8 then eat(2). think(0)
else think(0) || eat(2) fi fi fi fi fi fi fi fi
```

Run:

```
$ interp --timed --order=1 s08.aptop
order = 1, i = 0, chopstick = [⊥; ⊤; ⊤; ⊤; ⊥], thoughts = [1; 0; 0; 0; 0], meals = [0; 0; 0; 0; 0], time = 2
$ interp --timed --order=2 s08.aptop
order = 2, i = 0, chopstick = [⊥; ⊤; ⊤; ⊤; ⊥], thoughts = [1; 0; 0; 0; 0], meals = [0; 0; 0; 0; 0], time = 2
$ interp --timed --order=3 s08.aptop
order = 3, i = 0, chopstick = [⊥; ⊤; ⊤; ⊤; ⊥], thoughts = [1; 0; 0; 0; 0], meals = [0; 0; 0; 0; 0], time = 1
$ interp --timed --order=4 s08.aptop
order = 4, i = 0, chopstick = [⊥; ⊥; ⊥; ⊤; ⊥], thoughts = [1; 0; 0; 0; 0], meals = [0; 0; 0; 0; 0], time = 2
$ interp --timed --order=5 s08.aptop
order = 5, i = 0, chopstick = [⊥; ⊥; ⊥; ⊤; ⊥], thoughts = [1; 0; 0; 0; 0], meals = [0; 0; 0; 0; 0], time = 2
$ interp --timed --order=6 s08.aptop
order = 6, i = 0, chopstick = [⊥; ⊥; ⊥; ⊤; ⊥], thoughts = [1; 0; 0; 0; 0], meals = [0; 0; 0; 0; 0], time = 1
$ interp --timed --order=7 s08.aptop
order = 7, i = 0, chopstick = [⊥; ⊥; ⊤; ⊤; ⊥], thoughts = [1; 0; 0; 0; 0], meals = [0; 0; 1; 0; 0], time = 2
$ interp --timed --order=8 s08.aptop
order = 8, i = 0, chopstick = [⊥; ⊥; ⊤; ⊤; ⊥], thoughts = [1; 0; 0; 0; 0], meals = [0; 0; 1; 0; 0], time = 2
$ interp --timed --order=9 s08.aptop
order = 9, i = 0, chopstick = [⊥; ⊥; ⊤; ⊤; ⊥], thoughts = [1; 0; 0; 0; 0], meals = [0; 0; 1; 0; 0], time = 1
```

Ampheck, `(think i. up j) = (up j. think i) = (think i || up j)`:

```
state chopstick1: bin
state thoughts0: int
laws boolean

theorem think zero then up one: (thoughts0:= thoughts0 + 1. chopstick1:= ⊤) ≡ (chopstick1′ = ⊤ ∧ thoughts0′ = thoughts0 + 1)
    thoughts0:= thoughts0 + 1. chopstick1:= ⊤          assignment
=   thoughts0:= thoughts0 + 1. (chopstick1′ = ⊤ ∧ thoughts0′ = thoughts0)          substitution law
=   chopstick1′ = ⊤ ∧ thoughts0′ = thoughts0 + 1

theorem up one then think zero: (chopstick1:= ⊤. thoughts0:= thoughts0 + 1) ≡ (chopstick1′ = ⊤ ∧ thoughts0′ = thoughts0 + 1)
    chopstick1:= ⊤. thoughts0:= thoughts0 + 1          assignment
=   chopstick1:= ⊤. (chopstick1′ = chopstick1 ∧ thoughts0′ = thoughts0 + 1)          substitution law
=   chopstick1′ = ⊤ ∧ thoughts0′ = thoughts0 + 1
```

Ampheck, `(think i. down j) = (down j. think i) = (think i || down j)`:

```
state chopstick2: bin
state thoughts0: int
laws boolean

theorem think zero then down two: (thoughts0:= thoughts0 + 1. chopstick2:= ⊥) ≡ (chopstick2′ = ⊥ ∧ thoughts0′ = thoughts0 + 1)
    thoughts0:= thoughts0 + 1. chopstick2:= ⊥          assignment
=   thoughts0:= thoughts0 + 1. (chopstick2′ = ⊥ ∧ thoughts0′ = thoughts0)          substitution law
=   chopstick2′ = ⊥ ∧ thoughts0′ = thoughts0 + 1

theorem down two then think zero: (chopstick2:= ⊥. thoughts0:= thoughts0 + 1) ≡ (chopstick2′ = ⊥ ∧ thoughts0′ = thoughts0 + 1)
    chopstick2:= ⊥. thoughts0:= thoughts0 + 1          assignment
=   chopstick2:= ⊥. (chopstick2′ = chopstick2 ∧ thoughts0′ = thoughts0 + 1)          substitution law
=   chopstick2′ = ⊥ ∧ thoughts0′ = thoughts0 + 1
```

Ampheck, `(think i. eat j) = (eat j. think i) = (think i || eat j)`:

```
state chopstick2, chopstick3: bin
state thoughts0, meals2: int
laws boolean

theorem think zero then eat two: (thoughts0:= thoughts0 + 1. meals2:= meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi) ≡ (chopstick2′ = chopstick2 ∧ chopstick3′ = chopstick3 ∧ thoughts0′ = thoughts0 + 1 ∧ meals2′ = meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi)
    thoughts0:= thoughts0 + 1. meals2:= meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi          assignment
=   thoughts0:= thoughts0 + 1. (chopstick2′ = chopstick2 ∧ chopstick3′ = chopstick3 ∧ thoughts0′ = thoughts0 ∧ meals2′ = meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi)          substitution law
=   chopstick2′ = chopstick2 ∧ chopstick3′ = chopstick3 ∧ thoughts0′ = thoughts0 + 1 ∧ meals2′ = meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi

theorem eat two then think zero: (meals2:= meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi. thoughts0:= thoughts0 + 1) ≡ (chopstick2′ = chopstick2 ∧ chopstick3′ = chopstick3 ∧ thoughts0′ = thoughts0 + 1 ∧ meals2′ = meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi)
    meals2:= meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi. thoughts0:= thoughts0 + 1          assignment
=   meals2:= meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi. (chopstick2′ = chopstick2 ∧ chopstick3′ = chopstick3 ∧ thoughts0′ = thoughts0 + 1 ∧ meals2′ = meals2)          substitution law
=   chopstick2′ = chopstick2 ∧ chopstick3′ = chopstick3 ∧ thoughts0′ = thoughts0 + 1 ∧ meals2′ = meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi
```

To prove: up-up, up-down, down-down, eat-up, eat-down, eat-eat, deadlock.

### s09: Pick up two different chopsticks (slide 61, 24 s)

Different chopsticks can be picked up at the same time. Both sides assign the same array, but not the same item of it, so nothing needs protection. There is no lock. The interpreter runs each side on its own copy, and then takes from each copy the items that it assigned.

Program (s09.aptop, after the definitions):

```
chopstick:= [⊥;⊥;⊥;⊥;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
if order=1 then up(0). up(1)
else if order=2 then up(0) || up(1)
else up(1) || up(1) fi fi
```

Run:

```
$ interp --timed --order=1 s09.aptop
order = 1, i = 0, chopstick = [⊤; ⊤; ⊥; ⊥; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [0; 0; 0; 0; 0], time = 2
$ interp --timed --order=2 s09.aptop
order = 2, i = 0, chopstick = [⊤; ⊤; ⊥; ⊥; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [0; 0; 0; 0; 0], time = 1
$ interp --timed --order=3 s09.aptop
interp: both processes of a || assign chopstick 1
```

Ampheck, `(up i. up j) = (up i || up j)` if i⧧j:

```
state chopstick0, chopstick1: bin
laws boolean

theorem up zero then up one: (chopstick0:= ⊤. chopstick1:= ⊤) ≡ (chopstick0′ = ⊤ ∧ chopstick1′ = ⊤)
    chopstick0:= ⊤. chopstick1:= ⊤          assignment
=   chopstick0:= ⊤. (chopstick0′ = chopstick0 ∧ chopstick1′ = ⊤)          substitution law
=   chopstick0′ = ⊤ ∧ chopstick1′ = ⊤

theorem up one then up zero: (chopstick1:= ⊤. chopstick0:= ⊤) ≡ (chopstick0′ = ⊤ ∧ chopstick1′ = ⊤)
    chopstick1:= ⊤. chopstick0:= ⊤          assignment
=   chopstick1:= ⊤. (chopstick0′ = ⊤ ∧ chopstick1′ = chopstick1)          substitution law
=   chopstick0′ = ⊤ ∧ chopstick1′ = ⊤
```

To prove: up-down, down-down, eat-up, eat-down, eat-eat, deadlock.

### s10: Pick up one, put down another (slide 62, 14 s)

One chopstick can go up while a different one goes down. We cannot use this rule right away. But each transformation makes other ones possible.

Program (s10.aptop, after the definitions):

```
chopstick:= [⊥;⊥;⊤;⊤;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
if order=1 then up(0). down(2)
else if order=2 then down(2). up(0)
else up(0) || down(2) fi fi
```

Run:

```
$ interp --timed --order=1 s10.aptop
order = 1, i = 0, chopstick = [⊤; ⊥; ⊥; ⊤; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [0; 0; 0; 0; 0], time = 2
$ interp --timed --order=2 s10.aptop
order = 2, i = 0, chopstick = [⊤; ⊥; ⊥; ⊤; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [0; 0; 0; 0; 0], time = 2
$ interp --timed --order=3 s10.aptop
order = 3, i = 0, chopstick = [⊤; ⊥; ⊥; ⊤; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [0; 0; 0; 0; 0], time = 1
```

Ampheck, `(up i. down j) = (down j. up i) = (up i || down j)` if i⧧j:

```
state chopstick0, chopstick2: bin
laws boolean

theorem up zero then down two: (chopstick0:= ⊤. chopstick2:= ⊥) ≡ (chopstick0′ = ⊤ ∧ chopstick2′ = ⊥)
    chopstick0:= ⊤. chopstick2:= ⊥          assignment
=   chopstick0:= ⊤. (chopstick0′ = chopstick0 ∧ chopstick2′ = ⊥)          substitution law
=   chopstick0′ = ⊤ ∧ chopstick2′ = ⊥

theorem down two then up zero: (chopstick2:= ⊥. chopstick0:= ⊤) ≡ (chopstick0′ = ⊤ ∧ chopstick2′ = ⊥)
    chopstick2:= ⊥. chopstick0:= ⊤          assignment
=   chopstick2:= ⊥. (chopstick0′ = ⊤ ∧ chopstick2′ = chopstick2)          substitution law
=   chopstick0′ = ⊤ ∧ chopstick2′ = ⊥
```

To prove: down-down, eat-up, eat-down, eat-eat, deadlock.

### s11: Put down two different chopsticks (slide 63, 10 s)

And two different chopsticks can be put down at the same time.

Program (s11.aptop, after the definitions):

```
chopstick:= [⊤;⊤;⊥;⊥;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
if order=1 then down(0). down(1)
else down(0) || down(1) fi
```

Run:

```
$ interp --timed --order=1 s11.aptop
order = 1, i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [0; 0; 0; 0; 0], time = 2
$ interp --timed --order=2 s11.aptop
order = 2, i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [0; 0; 0; 0; 0], time = 1
```

Ampheck, `(down i. down j) = (down i || down j)` if i⧧j:

```
state chopstick0, chopstick1: bin
laws boolean

theorem down zero then down one: (chopstick0:= ⊥. chopstick1:= ⊥) ≡ (chopstick0′ = ⊥ ∧ chopstick1′ = ⊥)
    chopstick0:= ⊥. chopstick1:= ⊥          assignment
=   chopstick0:= ⊥. (chopstick0′ = chopstick0 ∧ chopstick1′ = ⊥)          substitution law
=   chopstick0′ = ⊥ ∧ chopstick1′ = ⊥

theorem down one then down zero: (chopstick1:= ⊥. chopstick0:= ⊥) ≡ (chopstick0′ = ⊥ ∧ chopstick1′ = ⊥)
    chopstick1:= ⊥. chopstick0:= ⊥          assignment
=   chopstick1:= ⊥. (chopstick0′ = ⊥ ∧ chopstick1′ = chopstick1)          substitution law
=   chopstick0′ = ⊥ ∧ chopstick1′ = ⊥
```

To prove: eat-up, eat-down, eat-eat, deadlock.

### s12: Eat while others pick up and put down (slide 64, 28 s)

Philosopher zero can eat while chopstick three goes up or down, because it is not one of the two that are used for eating. The condition matters. In the last two runs, chopstick one goes up before the meal, or after it. In one of them, nobody eats.

Program (s12.aptop, after the definitions):

```
chopstick:= [⊤;⊤;⊥;⊥;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
if order=1 then eat(0). up(3)
else if order=2 then up(3). eat(0)
else if order=3 then eat(0) || up(3)
else if order=4 then eat(0). down(4)
else if order=5 then down(4). eat(0)
else if order=6 then eat(0) || down(4)
else if order=7 then down(1). up(1). eat(0)
else down(1). eat(0). up(1) fi fi fi fi fi fi fi
```

Run:

```
$ interp --timed --order=1 s12.aptop
order = 1, i = 0, chopstick = [⊤; ⊤; ⊥; ⊤; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [1; 0; 0; 0; 0], time = 2
$ interp --timed --order=2 s12.aptop
order = 2, i = 0, chopstick = [⊤; ⊤; ⊥; ⊤; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [1; 0; 0; 0; 0], time = 2
$ interp --timed --order=3 s12.aptop
order = 3, i = 0, chopstick = [⊤; ⊤; ⊥; ⊤; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [1; 0; 0; 0; 0], time = 1
$ interp --timed --order=4 s12.aptop
order = 4, i = 0, chopstick = [⊤; ⊤; ⊥; ⊥; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [1; 0; 0; 0; 0], time = 2
$ interp --timed --order=5 s12.aptop
order = 5, i = 0, chopstick = [⊤; ⊤; ⊥; ⊥; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [1; 0; 0; 0; 0], time = 2
$ interp --timed --order=6 s12.aptop
order = 6, i = 0, chopstick = [⊤; ⊤; ⊥; ⊥; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [1; 0; 0; 0; 0], time = 1
$ interp --timed --order=7 s12.aptop
order = 7, i = 0, chopstick = [⊤; ⊤; ⊥; ⊥; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [1; 0; 0; 0; 0], time = 3
$ interp --timed --order=8 s12.aptop
order = 8, i = 0, chopstick = [⊤; ⊤; ⊥; ⊥; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [0; 0; 0; 0; 0], time = 3
```

Ampheck, `(eat i. up j) = (up j. eat i) = (eat i || up j)` if i⧧j ∧ i⊕1⧧j:

```
state chopstick0, chopstick1, chopstick3: bin
state meals0: int
laws boolean

theorem eat zero then up three: (meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi. chopstick3:= ⊤) ≡ (chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick3′ = ⊤ ∧ meals0′ = meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi)
    meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi. chopstick3:= ⊤          assignment
=   meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi. (chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick3′ = ⊤ ∧ meals0′ = meals0)          substitution law
=   chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick3′ = ⊤ ∧ meals0′ = meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi

theorem up three then eat zero: (chopstick3:= ⊤. meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi) ≡ (chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick3′ = ⊤ ∧ meals0′ = meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi)
    chopstick3:= ⊤. meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi          assignment
=   chopstick3:= ⊤. (chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick3′ = chopstick3 ∧ meals0′ = meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi)          substitution law
=   chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick3′ = ⊤ ∧ meals0′ = meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi
```

Ampheck, `(eat i. down j) = (down j. eat i) = (eat i || down j)` if i⧧j ∧ i⊕1⧧j:

```
state chopstick0, chopstick1, chopstick4: bin
state meals0: int
laws boolean

theorem eat zero then down four: (meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi. chopstick4:= ⊥) ≡ (chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick4′ = ⊥ ∧ meals0′ = meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi)
    meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi. chopstick4:= ⊥          assignment
=   meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi. (chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick4′ = ⊥ ∧ meals0′ = meals0)          substitution law
=   chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick4′ = ⊥ ∧ meals0′ = meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi

theorem down four then eat zero: (chopstick4:= ⊥. meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi) ≡ (chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick4′ = ⊥ ∧ meals0′ = meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi)
    chopstick4:= ⊥. meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi          assignment
=   chopstick4:= ⊥. (chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick4′ = chopstick4 ∧ meals0′ = meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi)          substitution law
=   chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick4′ = ⊥ ∧ meals0′ = meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi
```

To prove: eat-eat, deadlock.

### s13: Two who are not neighbors can eat (slide 65, 16 s)

Last: two philosophers can eat at the same time, if they are not neighbors. That is the tenth fact. Every one of them came from the one rule.

Program (s13.aptop, after the definitions):

```
chopstick:= [⊤;⊤;⊤;⊤;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
if order=1 then eat(0). eat(2)
else eat(0) || eat(2) fi
```

Run:

```
$ interp --timed --order=1 s13.aptop
order = 1, i = 0, chopstick = [⊤; ⊤; ⊤; ⊤; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [1; 0; 1; 0; 0], time = 2
$ interp --timed --order=2 s13.aptop
order = 2, i = 0, chopstick = [⊤; ⊤; ⊤; ⊤; ⊥], thoughts = [0; 0; 0; 0; 0], meals = [1; 0; 1; 0; 0], time = 1
```

Ampheck, `(eat i. eat j) = (eat i || eat j)` if i⧧j ∧ i⊕1⧧j ∧ i⧧j⊕1:

```
state chopstick0, chopstick1, chopstick2, chopstick3: bin
state meals0, meals2: int
laws boolean

theorem eat zero then eat two: (meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi. meals2:= meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi) ≡ (chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick2′ = chopstick2 ∧ chopstick3′ = chopstick3 ∧ meals0′ = meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi ∧ meals2′ = meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi)
    meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi. meals2:= meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi          assignment
=   meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi. (chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick2′ = chopstick2 ∧ chopstick3′ = chopstick3 ∧ meals0′ = meals0 ∧ meals2′ = meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi)          substitution law
=   chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick2′ = chopstick2 ∧ chopstick3′ = chopstick3 ∧ meals0′ = meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi ∧ meals2′ = meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi

theorem eat two then eat zero: (meals2:= meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi. meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi) ≡ (chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick2′ = chopstick2 ∧ chopstick3′ = chopstick3 ∧ meals0′ = meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi ∧ meals2′ = meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi)
    meals2:= meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi. meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi          assignment
=   meals2:= meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi. (chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick2′ = chopstick2 ∧ chopstick3′ = chopstick3 ∧ meals0′ = meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi ∧ meals2′ = meals2)          substitution law
=   chopstick0′ = chopstick0 ∧ chopstick1′ = chopstick1 ∧ chopstick2′ = chopstick2 ∧ chopstick3′ = chopstick3 ∧ meals0′ = meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi ∧ meals2′ = meals2 + if chopstick2 ∧ chopstick3 then 1 else 0 fi
```

To prove: deadlock.

### s14: Move the thinking to the front (slide 65, 16 s)

Now apply the rules. Philosopher two can think before the others put down, eat, and pick up. So the thinking moves to the front, next to the other thinking. Time eleven.

Program (s14.aptop, after the definitions):

```
chopstick:= [⊥;⊥;⊥;⊥;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
(think(0) || think(2)).
up(0). up(1). eat(0). down(0). down(1).
up(2). up(3). eat(2). down(2). down(3)
```

Run:

```
$ interp --timed s14.aptop
i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [1; 0; 1; 0; 0], meals = [1; 0; 1; 0; 0], time = 11
```

To prove: deadlock.

### s15: Two hands at a time (slide 65, 10 s)

Each philosopher uses two hands. Two chopsticks go up together, and two go down together. Time seven.

Program (s15.aptop, after the definitions):

```
chopstick:= [⊥;⊥;⊥;⊥;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
(think(0) || think(2)).
(up(0) || up(1)). eat(0). (down(0) || down(1)).
(up(2) || up(3)). eat(2). (down(2) || down(3))
```

Run:

```
$ interp --timed s15.aptop
i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [1; 0; 1; 0; 0], meals = [1; 0; 1; 0; 0], time = 7
```

To prove: deadlock.

### s16: Everybody picks up together (slide 65, 12 s)

Chopsticks two and three are not used by philosopher zero. So picking them up can move ahead of that meal. Time six.

Program (s16.aptop, after the definitions):

```
chopstick:= [⊥;⊥;⊥;⊥;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
(think(0) || think(2)).
(up(0) || up(1) || up(2) || up(3)).
eat(0). (down(0) || down(1)).
eat(2). (down(2) || down(3))
```

Run:

```
$ interp --timed s16.aptop
i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [1; 0; 1; 0; 0], meals = [1; 0; 1; 0; 0], time = 6
```

To prove: deadlock.

### s17: And they eat together (slide 65, 14 s)

Then the second meal moves next to the first one, and the putting down is all together. Time four, not twelve. This is as if the two philosophers were in parallel, and we never wrote a lock.

Program (s17.aptop, after the definitions):

```
chopstick:= [⊥;⊥;⊥;⊥;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
(think(0) || think(2)).
(up(0) || up(1) || up(2) || up(3)).
(eat(0) || eat(2)).
(down(0) || down(1) || down(2) || down(3))
```

Run:

```
$ interp --timed s17.aptop
i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [1; 0; 1; 0; 0], meals = [1; 0; 1; 0; 0], time = 4
```

To prove: deadlock.

### s18: Neighbors must take turns (slide 65, 22 s)

Neighbors gain less. They can think together, and chopstick two can go up early. But chopstick one must go up, be used, go down, go up again, be used again, and go down. No rule moves these past each other. Time seven. Nobody waits for a lock. The order is in the program.

Program (s18.aptop, after the definitions):

```
chopstick:= [⊥;⊥;⊥;⊥;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
if order=1 then P(0). P(1)
else (think(0) || think(1)). (up(0) || up(1) || up(2)). eat(0). (down(0) || down(1)). up(1). eat(1). (down(1) || down(2)) fi
```

Run:

```
$ interp --timed --order=1 s18.aptop
order = 1, i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [1; 1; 0; 0; 0], meals = [1; 1; 0; 0; 0], time = 12
$ interp --timed --order=2 s18.aptop
order = 2, i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [1; 1; 0; 0; 0], meals = [1; 1; 0; 0; 0], time = 7
```

To prove: deadlock.

### s19: No deadlock (slide 65, 30 s)

The one-at-a-time program cannot deadlock, because no action ever waits: from every state, philosopher zero has a final state. Each transformation gives an equal program, so none of them can add a deadlock. In this last run, all five have eaten, in time twelve and not thirty.

Program (s19.aptop, after the definitions):

```
chopstick:= [⊥;⊥;⊥;⊥;⊥]. thoughts:= [0;0;0;0;0]. meals:= [0;0;0;0;0].
(P(0) || P(2)). (P(1) || P(3)). P(4)
```

Run:

```
$ interp --timed s19.aptop
i = 0, chopstick = [⊥; ⊥; ⊥; ⊥; ⊥], thoughts = [1; 1; 1; 1; 1], meals = [1; 1; 1; 1; 1], time = 12
```

Ampheck, `∃σ′· P 0` if from every state σ:

```
state chopstick0, chopstick1: bin
state thoughts0, meals0: int
laws boolean

theorem philosopher zero has a final state: (∃chopstick0′: bin· ∃chopstick1′: bin· ∃thoughts0′: int· ∃meals0′: int· (thoughts0:= thoughts0 + 1. chopstick0:= ⊤. chopstick1:= ⊤. meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi. chopstick0:= ⊥. chopstick1:= ⊥)) ≡ (⊥: bin ∧ ⊥: bin)
    ∃chopstick0′: bin· ∃chopstick1′: bin· ∃thoughts0′: int· ∃meals0′: int· (thoughts0:= thoughts0 + 1. chopstick0:= ⊤. chopstick1:= ⊤. meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi. chopstick0:= ⊥. chopstick1:= ⊥)          assignment
=   ∃chopstick0′: bin· ∃chopstick1′: bin· ∃thoughts0′: int· ∃meals0′: int· (thoughts0:= thoughts0 + 1. chopstick0:= ⊤. chopstick1:= ⊤. meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi. chopstick0:= ⊥. (chopstick0′ = chopstick0 ∧ chopstick1′ = ⊥ ∧ thoughts0′ = thoughts0 ∧ meals0′ = meals0))          substitution law
=   ∃chopstick0′: bin· ∃chopstick1′: bin· ∃thoughts0′: int· ∃meals0′: int· (thoughts0:= thoughts0 + 1. chopstick0:= ⊤. chopstick1:= ⊤. meals0:= meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi. (chopstick0′ = ⊥ ∧ chopstick1′ = ⊥ ∧ thoughts0′ = thoughts0 ∧ meals0′ = meals0))          substitution law
=   ∃chopstick0′: bin· ∃chopstick1′: bin· ∃thoughts0′: int· ∃meals0′: int· (thoughts0:= thoughts0 + 1. chopstick0:= ⊤. chopstick1:= ⊤. (chopstick0′ = ⊥ ∧ chopstick1′ = ⊥ ∧ thoughts0′ = thoughts0 ∧ meals0′ = meals0 + if chopstick0 ∧ chopstick1 then 1 else 0 fi))          substitution law
=   ∃chopstick0′: bin· ∃chopstick1′: bin· ∃thoughts0′: int· ∃meals0′: int· (thoughts0:= thoughts0 + 1. chopstick0:= ⊤. (chopstick0′ = ⊥ ∧ chopstick1′ = ⊥ ∧ thoughts0′ = thoughts0 ∧ meals0′ = meals0 + if chopstick0 ∧ ⊤ then 1 else 0 fi))          substitution law
=   ∃chopstick0′: bin· ∃chopstick1′: bin· ∃thoughts0′: int· ∃meals0′: int· (thoughts0:= thoughts0 + 1. (chopstick0′ = ⊥ ∧ chopstick1′ = ⊥ ∧ thoughts0′ = thoughts0 ∧ meals0′ = meals0 + if ⊤ ∧ ⊤ then 1 else 0 fi))          substitution law
=   ∃chopstick0′: bin· ∃chopstick1′: bin· ∃thoughts0′: int· ∃meals0′: int· (chopstick0′ = ⊥ ∧ chopstick1′ = ⊥ ∧ thoughts0′ = thoughts0 + 1 ∧ meals0′ = meals0 + if ⊤ ∧ ⊤ then 1 else 0 fi)          one point
=   ∃chopstick0′: bin· ∃chopstick1′: bin· ∃thoughts0′: int· (chopstick0′ = ⊥ ∧ chopstick1′ = ⊥ ∧ thoughts0′ = thoughts0 + 1)          one point
=   ∃chopstick0′: bin· ∃chopstick1′: bin· (chopstick0′ = ⊥ ∧ chopstick1′ = ⊥)          one point
=   ∃chopstick0′: bin· (⊥: bin ∧ chopstick0′ = ⊥)          one point
=   ⊥: bin ∧ ⊥: bin
```

To prove: nothing open.

## What is proved, and what was only run

Checked by Ampheck, for every pair that Hehner's rule allows:

```
# What Ampheck checked for each rule: every pair i, j that the rule allows, in both orders.
# The state has the variables that the two actions use, and no others.
think-think: 10 pairs, 20 calculations
think-up: 25 pairs, 50 calculations
think-down: 25 pairs, 50 calculations
think-eat: 25 pairs, 50 calculations
up-up: 10 pairs, 20 calculations
up-down: 20 pairs, 40 calculations
down-down: 10 pairs, 20 calculations
eat-up: 15 pairs, 30 calculations
eat-down: 15 pairs, 30 calculations
eat-eat: 5 pairs, 10 calculations
```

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
