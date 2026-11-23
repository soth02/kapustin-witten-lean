import Mathlib.Analysis.SpecialFunctions.PolarCoord
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace KerRealLocal820KernelIntegral835

/-- On the polar target the Jacobian cancels the inverse norm. -/
theorem polar_kernel (B : ℝ) (p : ℝ × ℝ) (hp : p ∈ Complex.polarCoord.target) :
    ENNReal.ofReal p.1 •
      (Metric.ball (0 : ℂ) B).indicator (fun w => ENNReal.ofReal ‖w⁻¹‖)
        (Complex.polarCoord.symm p) =
      (Iio B ×ˢ (univ : Set ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) p := by
  have hr : 0 < p.1 := hp.1
  have hn : ‖Complex.polarCoord.symm p‖ = p.1 :=
    (Complex.norm_polarCoord_symm p).trans (abs_of_pos hr)
  by_cases hb : p.1 < B
  · have hw : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) B := by
      simpa only [Metric.mem_ball, dist_zero_right, hn] using hb
    have ht : p ∈ Iio B ×ˢ (univ : Set ℝ) := ⟨hb, mem_univ _⟩
    rw [indicator_of_mem hw, indicator_of_mem ht, smul_eq_mul, norm_inv, hn,
      ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
  · have hw : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) B := by
      simpa only [Metric.mem_ball, dist_zero_right, hn] using hb
    have ht : p ∉ Iio B ×ˢ (univ : Set ℝ) := fun h => hb h.1
    simp only [indicator_of_not_mem hw, indicator_of_not_mem ht, smul_zero]

/-- Nonnegative integral first: no totalized Bochner integral is used here. -/
theorem lintegral_norm_inverse_ball_zero (B : ℝ) (hB : 0 < B) :
    (∫⁻ w : ℂ in Metric.ball 0 B, ENNReal.ofReal ‖w⁻¹‖) =
      ENNReal.ofReal (2 * Real.pi * B) := by
  rw [← lintegral_indicator measurableSet_ball,
    ← Complex.lintegral_comp_polarCoord_symm]
  calc
    _ = ∫⁻ p : ℝ × ℝ in Complex.polarCoord.target,
        (Iio B ×ˢ (univ : Set ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) p := by
      apply setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
      filter_upwards with p hp using polar_kernel B p hp
    _ = volume (Ioo (0 : ℝ) B ×ˢ Ioo (-Real.pi) Real.pi) := by
      rw [setLIntegral_indicator (measurableSet_Iio.prod MeasurableSet.univ),
        setLIntegral_const, one_mul]
      congr 1
      ext p
      simp only [Complex.polarCoord_target, mem_inter_iff, mem_prod, mem_Iio,
        mem_univ, and_true, mem_Ioi, mem_Ioo]
      tauto
    _ = ENNReal.ofReal (2 * Real.pi * B) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
        sub_zero, ← ENNReal.ofReal_mul hB.le]
      congr 1
      ring

theorem lintegral_norm_inverse_ball (a : ℂ) (B : ℝ) (hB : 0 < B) :
    (∫⁻ w : ℂ in Metric.ball a B, ENNReal.ofReal ‖(w-a)⁻¹‖) =
      ENNReal.ofReal (2 * Real.pi * B) := by
  have ht : (fun w : ℂ => w - a) ⁻¹' Metric.ball 0 B = Metric.ball a B := by
    ext w
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, dist_eq_norm, sub_zero]
  have h := (measurePreserving_sub_right (volume : Measure ℂ) a).setLIntegral_comp_preimage
    (s := Metric.ball 0 B) measurableSet_ball
    (measurable_inv.norm.ennreal_ofReal)
  rw [ht] at h
  exact h.trans (lintegral_norm_inverse_ball_zero B hB)

theorem inverse_integrableOn_ball (a : ℂ) (B : ℝ) (hB : 0 < B) :
    IntegrableOn (fun w : ℂ => (w-a)⁻¹) (Metric.ball a B) := by
  refine ⟨((measurable_id.sub measurable_const).inv).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_norm_inverse_ball a B hB]
  exact ENNReal.ofReal_lt_top

theorem integral_norm_inverse_ball (a : ℂ) (B : ℝ) (hB : 0 < B) :
    (∫ w : ℂ in Metric.ball a B, ‖(w-a)⁻¹‖) = 2 * Real.pi * B := by
  have hi := inverse_integrableOn_ball a B hB
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun w => norm_nonneg ((w-a)⁻¹))
    hi.aestronglyMeasurable.norm, lintegral_norm_inverse_ball a B hB,
    ENNReal.toReal_ofReal (by positivity)]

end KerRealLocal820KernelIntegral835
