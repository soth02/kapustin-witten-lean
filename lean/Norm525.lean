import Jensen525
import Window525

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Input2SteklovContraction525

theorem square_eLpNorm {K : Type*} [NormedAddCommGroup K]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → K) :
    eLpNorm f 2 μ ^ (2 : ℕ) = ∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ := by
  have H := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := (2 : ℝ≥0))
    (by norm_num)
  simpa [ENNReal.rpow_natCast, ENNReal.ofReal_pow, ofReal_norm_eq_enorm] using H

theorem global_window_contraction {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℝ K] [CompleteSpace K]
    (g : ℝ → K) (hg : MemLp g 2 volume) (hgm : StronglyMeasurable g)
    (a c h : ℝ) (hh : 0 < h) :
    eLpNorm (fun R : ℝ => h⁻¹ • ∫ t in R..R+h, g t) 2
      (volume.restrict (Ioo a c)) ≤ eLpNorm g 2 volume := by
  let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (‖g t‖^2)
  have hF : Measurable F := (hgm.norm.measurable.pow_const 2).ennreal_ofReal
  have HB (R : ℝ) : ENNReal.ofReal (‖h⁻¹ • ∫ t in R..R+h, g t‖^2) ≤
      ENNReal.ofReal h⁻¹ * ∫⁻ s in Ioc 0 h, F (R+s) := by
    have hgR : MemLp g 2 (volume.restrict (Ioc R (R+h))) :=
      hg.mono_measure Measure.restrict_le_self
    have H := ENNReal.ofReal_le_ofReal (interval_jensen R h hh g hgR)
    rw [ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr hh))] at H
    have he : (∫ t in R..R+h, ‖g t‖^2) = ∫ s in (0:ℝ)..h, ‖g (R+s)‖^2 := by
      simpa [add_comm] using (intervalIntegral.integral_comp_add_right
        (fun t => ‖g t‖^2) R (a := (0:ℝ)) (b := h)).symm
    have hs : Integrable (fun s => ‖g (R+s)‖^2) (volume.restrict (Ioc 0 h)) := by
      have T := (hg.comp_measurePreserving (measurePreserving_add_left volume R)).norm.integrable_sq
      exact T.mono_measure Measure.restrict_le_self
    rw [he, intervalIntegral.integral_of_le hh.le,
      ofReal_integral_eq_lintegral_ofReal hs (Filter.Eventually.of_forall (fun s => sq_nonneg _))] at H
    exact H
  have H := lintegral_mono HB (μ := volume.restrict (Ioo a c))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at H
  have W := window_mass_le F hF a c h
  have T := H.trans (mul_le_mul_left' W (ENNReal.ofReal h⁻¹))
  have hc : ENNReal.ofReal h⁻¹ * ENNReal.ofReal h = 1 := by
    rw [← ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr hh)), inv_mul_cancel₀ hh.ne', ENNReal.ofReal_one]
  rw [← mul_assoc, hc, one_mul] at T
  rw [← square_eLpNorm, ← square_eLpNorm] at T
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  simpa only [ENNReal.rpow_two] using T

end Input2SteklovContraction525
