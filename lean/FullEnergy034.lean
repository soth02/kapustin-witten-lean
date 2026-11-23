/-
FullEnergy034 — join of the accepted modal passage (029, Theorem B) and the accepted zero-mode sign (033)
into the unconditional original full-field energy sign.  Target FULL-E-Lean (card
work/kw-three-track-program-012/cards/FULL-E-Lean.md).  Two accepted suppliers only; the written 109
binding fixes the statement and shape and is not cited by the proof term.
-/
import ZeroEnergyResidual033
import ModeConvergence029

set_option autoImplicit false

namespace KWFullEnergy034

/-- **FULL-E-Lean.** The original pair energy is nonnegative for every core pair at every radius:
no mode assumption, no premise. -/
theorem actual_full_energy034 :
    ∀ (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
      (r : ℝ) (hr : 0 < r), 0 ≤ KWEnergy085.E085 q hq r hr :=
  fun q hq r hr =>
    KWModeConv029.mode_passage_B029 q hq r hr
      (fun p hp hm => KWZeroEnergyResidual033.actual_zero_energy033 p hp r hr hm)

end KWFullEnergy034
