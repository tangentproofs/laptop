import Ampheck.Twins

/-!
# Dining philosophers: the calculations of the video, proved in Lean

The calculations in `docs/dining-video/ampheck` are written by
`scripts/dining_steps.py` and checked by Ampheck. Here `ampheck_proofs` checks
them again and turns each one into a Lean theorem, so each step is also proved
by Lean. Each file has a state of its own: the variables that its two actions use.

`s19-deadlock.calc` is about philosopher zero. `Dining.implementable_Pi` proves the
claim for each philosopher.

The rules for every `i` and `j`, and for any `think` and `eat`, are in
`Aptop.Concurrency.DiningPhilosophers`.
-/

namespace Aptop.Examples.Dining

namespace S03Wrong
ampheck_proofs "../../../docs/dining-video/ampheck/s03-wrong.calc"
end S03Wrong

namespace S07ThinkThink
ampheck_proofs "../../../docs/dining-video/ampheck/s07-think-think.calc"
end S07ThinkThink

namespace S08ThinkDown
ampheck_proofs "../../../docs/dining-video/ampheck/s08-think-down.calc"
end S08ThinkDown

namespace S08ThinkEat
ampheck_proofs "../../../docs/dining-video/ampheck/s08-think-eat.calc"
end S08ThinkEat

namespace S08ThinkUp
ampheck_proofs "../../../docs/dining-video/ampheck/s08-think-up.calc"
end S08ThinkUp

namespace S09UpUp
ampheck_proofs "../../../docs/dining-video/ampheck/s09-up-up.calc"
end S09UpUp

namespace S10UpDown
ampheck_proofs "../../../docs/dining-video/ampheck/s10-up-down.calc"
end S10UpDown

namespace S11DownDown
ampheck_proofs "../../../docs/dining-video/ampheck/s11-down-down.calc"
end S11DownDown

namespace S12EatDown
ampheck_proofs "../../../docs/dining-video/ampheck/s12-eat-down.calc"
end S12EatDown

namespace S12EatUp
ampheck_proofs "../../../docs/dining-video/ampheck/s12-eat-up.calc"
end S12EatUp

namespace S13EatEat
ampheck_proofs "../../../docs/dining-video/ampheck/s13-eat-eat.calc"
end S13EatEat

namespace S19Deadlock
ampheck_proofs "../../../docs/dining-video/ampheck/s19-deadlock.calc"
end S19Deadlock

end Aptop.Examples.Dining
