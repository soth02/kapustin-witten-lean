import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

set_option autoImplicit false

open MeasureTheory

namespace Input2HinvOneD491

theorem periodic_shift_invariant_eq_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) (hper : Function.Periodic f (2 * Real.pi))
    (hinv : ∀ᵐ θ ∂(volume : Measure ℝ),
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))), f (θ + t) = f θ) :
    ∀ᵐ θ ∂(volume : Measure ℝ),
      f θ = (2 * Real.pi)⁻¹ • ∫ s in (0 : ℝ)..(2 * Real.pi), f s := by
  filter_upwards [hinv] with θ hθ
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hc : (∫ t in (0 : ℝ)..(2 * Real.pi), f (θ + t)) =
      (2 * Real.pi) • f θ := by
    rw [intervalIntegral.integral_of_le hp.le]
    have hθ' : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))),
        f (θ + t) = f θ := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hθ
    rw [integral_congr_ae hθ']
    simp [hp.le]
  have hs : (∫ t in (0 : ℝ)..(2 * Real.pi), f (θ + t)) =
      ∫ s in (0 : ℝ)..(2 * Real.pi), f s := by
    rw [intervalIntegral.integral_comp_add_left]
    simpa using hper.intervalIntegral_add_eq θ 0
  rw [← hs, hc, smul_smul, inv_mul_cancel₀ (ne_of_gt hp), one_smul]

end Input2HinvOneD491
