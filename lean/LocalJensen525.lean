import Jensen525

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal
namespace Input2SteklovContraction525

/-- The first discriminator in the frozen contract, with its literal local data.
The left boundary R=a is also allowed since the integration interval is Ioc. -/
theorem local_pointwise_jensen {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (a c h0 h : ℝ) (hh : 0 < h) (hhh0 : h ≤ h0)
    (g : ℝ → K) (hg : MemLp g 2 (volume.restrict (Ioo a (c+h0))))
    (R : ℝ) (hRa : a ≤ R) (hRc : R < c) :
    ‖h⁻¹ • ∫ t in R..R+h, g t‖^2 ≤
      h⁻¹ * ∫ t in R..R+h, ‖g t‖^2 := by
  apply interval_jensen R h hh g
  apply hg.mono_measure
  apply Measure.restrict_mono _ (le_refl _)
  intro t ht
  constructor <;> linarith [ht.1, ht.2]

end Input2SteklovContraction525
