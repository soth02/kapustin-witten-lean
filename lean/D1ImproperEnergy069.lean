/-
Packet 069 primary target: the UNCONDITIONAL improper-energy statement for the actual
charge-one D1 profile class.

This is the exact plan-069 three-clause consumer.  The only hypothesis is `D1Spec066 ζ`;
the pole-side estimate that packet 068 had to assume is now supplied by the proved
`KWResidual069.residual_bound069`, so nothing here is conditional on an unproved bound.

Scope, honestly: the conclusion is (i) genuine interval integrability of the shifted
representative on `[0,1]`, (ii) nonnegativity of the profile energy `Q067 ζ`, and (iii)
convergence of the ACTUAL density integrals `∫ t in a..b, density067 ζ t` to that finite
number as `b → 1⁻`, from EVERY cutoff `a` inside the collar.  It is NOT absolute
integrability of the raw density, NOT a statement about all angular modes, NOT a physical
energy identification and NOT a KW existence theorem.
-/
import ResidualBound069
import D1ImproperEnergy068

set_option autoImplicit false

namespace KWGlobal069

open KWGlobal067 KWPole066 KWCompact061 KWProjector054
open MeasureTheory intervalIntegral Filter Set

/-- PLAN-069 PRIMARY TARGET.  D1-only, unconditional. -/
theorem d1_improper_energy_nonneg069
    (ζ : ℝ → Fin 24 → ℂ) (hζ : KWPole066.D1Spec066 ζ) :
    IntervalIntegrable (KWGlobal067.shifted067 ζ) volume 0 1 ∧
    0 ≤ KWGlobal067.Q067 ζ ∧
    ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) delta, ζ t = 0) ∧
      ∀ a ∈ Set.Ioo (0 : ℝ) delta,
        Tendsto (fun b => ∫ t in a..b, KWGlobal067.density067 ζ t)
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (KWGlobal067.Q067 ζ)) := by
  refine KWGlobal068.d1_improper_energy_of_residual068 ζ hζ ?_
  obtain ⟨C, hC0, hC⟩ := KWResidual069.residual_bound069
  exact ⟨C, hC0, fun h hh0 hh1 x => Or.inr (hC h hh0 hh1 x)⟩

end KWGlobal069

#print axioms KWGlobal069.d1_improper_energy_nonneg069
