import Input2ProbabilityL2Jensen064
import Input2FullVolumeL2TranslationContinuity063
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal ContDiff
namespace Input2FullVolumeConvolutionL2Bounds095
open KWSeamm280 KWSzaHtail258

/-- The square identity is valid even for infinite seminorms and raw representatives. -/
theorem l2_square (f : X3 → CValue) (mu : Measure X3) :
    eLpNorm f 2 mu ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂mu := by
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := mu)
    (p := (2 : NNReal)) (by norm_num))

theorem memLp_of_square_finite (f : X3 → CValue) (mu : Measure X3)
    (hf : AEStronglyMeasurable f mu)
    (hs : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂mu) < ⊤) : MemLp f 2 mu := by
  refine ⟨hf, ?_⟩
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).2
  simpa using hs

/-- Infinite-energy slices satisfy the inequality trivially; finite slices use accepted Jensen. -/
theorem probability_square (nu : Measure X3) [IsProbabilityMeasure nu]
    (F : X3 → CValue) (hF : StronglyMeasurable F) :
    ‖∫ y, F y ∂nu‖ₑ ^ (2 : ℕ) ≤ ∫⁻ y, ‖F y‖ₑ ^ (2 : ℕ) ∂nu := by
  by_cases h : (∫⁻ y, ‖F y‖ₑ ^ (2 : ℕ) ∂nu) = ⊤
  · simp only [h, le_top]
  · exact (Input2ProbabilityL2Jensen064.probability_integral_sq_le nu F
      (memLp_of_square_finite F nu hF.aestronglyMeasurable (lt_top_iff_ne_top.mpr h))).2

/-- A two-variable probability estimate. It neither asserts membership nor assumes output L2. -/
theorem average_square (nu : Measure X3) [IsProbabilityMeasure nu]
    (F : X3 → X3 → CValue) (hF : StronglyMeasurable (Function.uncurry F)) :
    eLpNorm (fun x => ∫ y, F x y ∂nu) 2 (volume : Measure X3) ^ (2 : ℕ) ≤
      ∫⁻ y, eLpNorm (fun x => F x y) 2 (volume : Measure X3) ^ (2 : ℕ) ∂nu := by
  rw [l2_square]
  calc
    (∫⁻ x, ‖∫ y, F x y ∂nu‖ₑ ^ (2 : ℕ) ∂(volume : Measure X3)) ≤
        ∫⁻ x, ∫⁻ y, ‖F x y‖ₑ ^ (2 : ℕ) ∂nu ∂(volume : Measure X3) :=
      lintegral_mono fun _ => probability_square nu _ hF.of_uncurry_left
    _ = ∫⁻ y, ∫⁻ x, ‖F x y‖ₑ ^ (2 : ℕ) ∂(volume : Measure X3) ∂nu :=
      lintegral_lintegral_swap (hF.enorm.pow_const 2).aemeasurable
    _ = ∫⁻ y, eLpNorm (fun x => F x y) 2 (volume : Measure X3) ^ (2 : ℕ) ∂nu :=
      lintegral_congr fun y => (l2_square (fun x => F x y) volume).symm

/-- Normalized nonnegative density really defines a probability measure. -/
theorem density_probability (rho : X3 → ℝ)
    (hrhoi : Integrable rho (volume : Measure X3)) (hrhon : ∀ y, 0 ≤ rho y)
    (hrhom : (∫ y, rho y ∂(volume : Measure X3)) = 1) :
    IsProbabilityMeasure ((volume : Measure X3).withDensity (fun y => ENNReal.ofReal (rho y))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hrhoi (Filter.Eventually.of_forall hrhon), hrhom]
  simp

/-- Density conversion uses the real scalar action and the exact convolution sign. -/
theorem density_mean (rho : X3 → ℝ) (hrhom : Measurable rho) (hrhon : ∀ y, 0 ≤ rho y)
    (F : X3 → CValue) :
    (∫ y, F y ∂(volume : Measure X3).withDensity (fun y => ENNReal.ofReal (rho y))) =
      ∫ y, rho y • F y ∂(volume : Measure X3) := by
  rw [integral_withDensity_eq_integral_toReal_smul hrhom.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext y
  rw [ENNReal.toReal_ofReal (hrhon y)]

theorem normalized_convolution_l2_bounds
    (g : X3 → CValue) (hg : MemLp g 2 (volume : Measure X3))
    (rho : X3 → ℝ) (hrho : ContDiff ℝ ∞ rho)
    (hrhoc : HasCompactSupport rho)
    (hrhoi : Integrable rho (volume : Measure X3))
    (hrhon : ∀ y : X3, 0 ≤ rho y)
    (hrhom : (∫ y, rho y ∂(volume : Measure X3)) = 1) :
    let v : X3 → CValue :=
      fun x => ∫ y, rho y • g (x - y) ∂(volume : Measure X3)
    MemLp v 2 (volume : Measure X3) ∧
      eLpNorm v 2 (volume : Measure X3) ≤
        eLpNorm g 2 (volume : Measure X3) ∧
      eLpNorm (fun x => v x - g x) 2 (volume : Measure X3) ^ (2 : ℕ) ≤
        ∫⁻ y, ENNReal.ofReal (rho y) *
          eLpNorm (fun x => g (x - y) - g x) 2
            (volume : Measure X3) ^ (2 : ℕ) ∂(volume : Measure X3) := by
  let b := hg.aestronglyMeasurable.mk g
  have hb : StronglyMeasurable b := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hgb : g =ᵐ[(volume : Measure X3)] b := hg.aestronglyMeasurable.ae_eq_mk
  have hbLp : MemLp b 2 (volume : Measure X3) :=
    ⟨hb.aestronglyMeasurable, (eLpNorm_congr_ae hgb) ▸ hg.eLpNorm_lt_top⟩
  let nu := (volume : Measure X3).withDensity (fun y => ENNReal.ofReal (rho y))
  letI : IsProbabilityMeasure nu := density_probability rho hrhoi hrhon hrhom
  let v : X3 → CValue := fun x => ∫ y, rho y • g (x - y) ∂(volume : Measure X3)
  let vb : X3 → CValue := fun x => ∫ y, b (x - y) ∂nu
  have hvb : vb = v := by
    have heq := convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] CValue →L[ℝ] CValue) (Filter.EventuallyEq.rfl (f := rho)) hgb
    funext x
    change (∫ y, b (x - y) ∂(volume : Measure X3).withDensity
      (fun y => ENNReal.ofReal (rho y))) = v x
    rw [density_mean rho hrho.continuous.measurable hrhon]
    exact (congrArg (fun f : X3 → CValue => f x) heq).symm
  have hvcont : Continuous v := by
    exact hrhoc.continuous_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] CValue →L[ℝ] CValue)
      hrho.continuous (hg.locallyIntegrable (by norm_num))
  have hF : StronglyMeasurable (fun q : X3 × X3 => b (q.1 - q.2)) :=
    hb.comp_measurable (measurable_fst.sub measurable_snd)
  have htrans (y : X3) : eLpNorm (fun x => b (x - y)) 2 (volume : Measure X3) =
      eLpNorm b 2 (volume : Measure X3) :=
    (Input2FullVolumeL2TranslationContinuity063.translation_memLp_and_isometry b hbLp y).2
  have hsq : eLpNorm v 2 (volume : Measure X3) ^ (2 : ℕ) ≤
      eLpNorm g 2 (volume : Measure X3) ^ (2 : ℕ) := by
    have h := average_square nu (fun x y => b (x - y)) hF
    simp_rw [htrans] at h
    change eLpNorm vb 2 (volume : Measure X3) ^ (2 : ℕ) ≤
      ∫⁻ y, eLpNorm b 2 (volume : Measure X3) ^ (2 : ℕ) ∂nu at h
    rw [hvb] at h
    simpa only [lintegral_const, measure_univ, mul_one, ← eLpNorm_congr_ae hgb] using h
  have hnorm : eLpNorm v 2 (volume : Measure X3) ≤ eLpNorm g 2 (volume : Measure X3) := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1
    simpa only [ENNReal.rpow_two] using hsq
  have hvLp : MemLp v 2 (volume : Measure X3) :=
    ⟨hvcont.aestronglyMeasurable, lt_of_le_of_lt hnorm hg.eLpNorm_lt_top⟩
  refine ⟨hvLp, hnorm, ?_⟩
  have htotal : (∫⁻ x, ∫⁻ y, ‖b (x - y)‖ₑ ^ (2 : ℕ) ∂nu
      ∂(volume : Measure X3)) < ⊤ := by
    rw [lintegral_lintegral_swap (hF.enorm.pow_const 2).aemeasurable]
    simp_rw [← l2_square, htrans]
    simpa only [lintegral_const, measure_univ, mul_one] using ENNReal.pow_lt_top hbLp.eLpNorm_lt_top
  have hslice := ae_lt_top (hF.enorm.pow_const 2).lintegral_prod_right' htotal.ne
  have hsub : (fun x => ∫ y, b (x - y) - b x ∂nu) =ᵐ[(volume : Measure X3)]
      (fun x => v x - g x) := by
    filter_upwards [hslice, hgb] with x hx hbx
    have hmem : MemLp (fun y => b (x - y)) 2 nu :=
      memLp_of_square_finite _ nu
        (hb.comp_measurable (measurable_const.sub measurable_id)).aestronglyMeasurable hx
    rw [integral_sub (hmem.integrable (by norm_num)) (integrable_const (b x))]
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      one_smul, ← hbx] using congrArg (fun f : X3 → CValue => f x - g x) hvb
  have hH : StronglyMeasurable (fun q : X3 × X3 => b (q.1 - q.2) - b q.1) :=
    hF.sub hb.fst
  have herr := average_square nu (fun x y => b (x - y) - b x) hH
  rw [eLpNorm_congr_ae hsub] at herr
  have hE (y : X3) : eLpNorm (fun x => b (x - y) - b x) 2 (volume : Measure X3) =
      eLpNorm (fun x => g (x - y) - g x) 2 (volume : Measure X3) := by
    apply eLpNorm_congr_ae
    have ht := (measurePreserving_sub_right (volume : Measure X3) y).quasiMeasurePreserving.ae_eq hgb
    filter_upwards [ht, hgb] with x hx hx'
    exact congrArg₂ (fun a c : CValue => a - c) hx.symm hx'.symm
  have hEm : Measurable (fun y => eLpNorm (fun x => b (x - y) - b x) 2
      (volume : Measure X3) ^ (2 : ℕ)) := by
    simp_rw [l2_square]
    exact (hH.enorm.pow_const 2).lintegral_prod_left'
  rw [lintegral_withDensity_eq_lintegral_mul volume hrho.continuous.measurable.ennreal_ofReal hEm] at herr
  simpa only [Pi.mul_apply, hE] using herr

end Input2FullVolumeConvolutionL2Bounds095
