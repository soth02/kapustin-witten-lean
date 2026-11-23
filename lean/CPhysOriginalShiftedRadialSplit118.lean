import CPhysOriginalRadialProfileSquareIntegrable118
import CPhysOriginalRadialHeightFubini113

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace CPhysOriginalShiftedRadialSplit118
theorem square_sub_half_smul (a b : KWCPhys363.C24) :
    KWCPhys363.square (a - (1 / 2 : ℂ) • b) =
      KWCPhys363.square a -
        (∑ k : Fin 24, starRingEnd ℂ (b k) * a k).re +
        KWCPhys363.square b / 4 := by
  have coord (x y : ℂ) : ‖x - (1 / 2 : ℂ) * y‖ ^ 2 =
      ‖x‖ ^ 2 - (starRingEnd ℂ y * x).re + ‖y‖ ^ 2 / 4 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
    <;> ring
  unfold KWCPhys363.square
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [coord]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_div,
    Complex.re_sum]
theorem original_shifted_radial_square_split
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    (∫⁻ t : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (KWCPhys363.square
          (KWCPhys363.radialDeriv v n t h -
            (1 / 2 : ℂ) • KWCPhys363.extend (KWCPhys363.prof v n t) h))) =
      (∫⁻ t : ℝ, KWCPhys363.Rad v n t) +
        ∫⁻ t : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal
            (KWCPhys363.square (KWCPhys363.extend (KWCPhys363.prof v n t) h) / 4) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod
    ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))
  let A : ℝ × ℝ → ℝ := fun th =>
    KWCPhys363.square (KWCPhys363.radialDeriv v n th.1 th.2)
  let B : ℝ × ℝ → ℝ := fun th =>
    KWCPhys363.square (KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2)
  let J : ℝ × ℝ → ℝ := fun th =>
    (∑ k : Fin 24,
      starRingEnd ℂ (KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2 k) *
        KWCPhys363.radialDeriv v n th.1 th.2 k).re
  let S : ℝ × ℝ → ℝ := fun th => KWCPhys363.square
    (KWCPhys363.radialDeriv v n th.1 th.2 -
      (1 / 2 : ℂ) • KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2)
  have hpoint : S = fun th => A th - J th + B th / 4 := by
    funext th
    exact square_sub_half_smul _ _
  obtain ⟨hA, hB⟩ : Integrable A μ ∧ Integrable B μ :=
    CPhysOriginalRadialProfileSquareIntegrable118.original_radial_and_profile_square_integrable
      v hv n
  obtain ⟨hJ, hz⟩ : Integrable J μ ∧ (∫ th, J th ∂μ) = 0 :=
    CPhysOriginalRadialHeightFubini113.original_radial_pairing_height_integral_zero v hv n
  have hQ : Integrable (fun th => B th / 4) μ := hB.div_const 4
  have hS : Integrable S μ := by
    rw [hpoint]
    exact (hA.sub hJ).add hQ
  have hAnn (th : ℝ × ℝ) : 0 ≤ A th :=
    CPhysOriginalRadialProfileSquareIntegrable118.square_nonneg _
  have hQnn (th : ℝ × ℝ) : 0 ≤ B th / 4 :=
    div_nonneg (CPhysOriginalRadialProfileSquareIntegrable118.square_nonneg _) (by norm_num)
  have hSnn (th : ℝ × ℝ) : 0 ≤ S th :=
    CPhysOriginalRadialProfileSquareIntegrable118.square_nonneg _
  have hi : (∫ th, S th ∂μ) = (∫ th, A th ∂μ) + ∫ th, B th / 4 ∂μ := by
    rw [hpoint]
    change (∫ th, (A - J) th + B th / 4 ∂μ) = _
    rw [integral_add (hA.sub hJ) hQ]
    change (∫ th, A th - J th ∂μ) + (∫ th, B th / 4 ∂μ) = _
    rw [integral_sub hA hJ, hz, sub_zero]
  have hp : (∫⁻ th, ENNReal.ofReal (S th) ∂μ) =
      (∫⁻ th, ENNReal.ofReal (A th) ∂μ) + ∫⁻ th, ENNReal.ofReal (B th / 4) ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hS (Filter.Eventually.of_forall hSnn),
      hi, ENNReal.ofReal_add (integral_nonneg hAnn) (integral_nonneg hQnn),
      ofReal_integral_eq_lintegral_ofReal hA (Filter.Eventually.of_forall hAnn),
      ofReal_integral_eq_lintegral_ofReal hQ (Filter.Eventually.of_forall hQnn)]
  rw [lintegral_prod (fun th : ℝ × ℝ => ENNReal.ofReal (S th))
      (ENNReal.measurable_ofReal.comp_aemeasurable hS.aestronglyMeasurable.aemeasurable),
    lintegral_prod (fun th : ℝ × ℝ => ENNReal.ofReal (A th))
      (ENNReal.measurable_ofReal.comp_aemeasurable hA.aestronglyMeasurable.aemeasurable),
    lintegral_prod (fun th : ℝ × ℝ => ENNReal.ofReal (B th / 4))
      (ENNReal.measurable_ofReal.comp_aemeasurable hQ.aestronglyMeasurable.aemeasurable)] at hp
  exact hp
end CPhysOriginalShiftedRadialSplit118
