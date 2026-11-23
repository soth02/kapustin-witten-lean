import CPhysOriginalMixedDensityCancellation185
import CPhysOriginalRadialProfileSquareIntegrable118
import CPhysOriginalShiftedOutputSquareIntegrability216
import Mathlib.MeasureTheory.Integral.Prod
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ENNReal
open KWCPhys363
namespace CPhysOriginalCombinedOutputSquareSplit216

/-- Finite-coordinate complex square of a sum: the mixed term is twice the real
part of the Hermitian pairing `∑ star (x i) * y i`. -/
theorem square_add_pairing (x y : C24) :
    square (x + y) =
      square x + square y + 2 * (∑ i : Fin 24, star (x i) * y i).re := by
  have coord (a b : ℂ) :
      ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (star a * b).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def]
    simp [Complex.mul_re, Complex.add_re, Complex.add_im]
    ring
  unfold square
  simp only [Pi.add_apply]
  simp_rw [coord]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Complex.re_sum, Finset.mul_sum]

theorem original_combined_output_square_split
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    (∫⁻ t : ℝ, ∫⁻ h : ℝ in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (square
        (radialDeriv v n t h +
          (Tn n (prof v n t) h -
            (1 / 2 : ℂ) • extend (prof v n t) h)))) =
      ∫⁻ t : ℝ, (Rad v n t + Bn n (prof v n t)) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod
    ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))
  let z : ℝ × ℝ → C24 := fun th =>
    Tn n (prof v n th.1) th.2 - (1 / 2 : ℂ) • extend (prof v n th.1) th.2
  let R : ℝ × ℝ → ℝ := fun th => square (radialDeriv v n th.1 th.2)
  let Q : ℝ × ℝ → ℝ := fun th => square (z th)
  let A : ℝ × ℝ → ℝ := fun th =>
    (∑ i : Fin 24, star (radialDeriv v n th.1 th.2 i) * z th i).re
  let S : ℝ × ℝ → ℝ := fun th => square (radialDeriv v n th.1 th.2 + z th)
  have hpoint : S = fun th => R th + Q th + 2 * A th := by
    funext th
    exact square_add_pairing _ _
  have hR : Integrable R μ :=
    (CPhysOriginalRadialProfileSquareIntegrable118.original_radial_and_profile_square_integrable
      v hv n).1
  have hQ : Integrable Q μ :=
    CPhysOriginalShiftedOutputSquareIntegrability216.original_shifted_output_square_product_integrable
      v hv n
  have hA : Integrable A μ :=
    (CPhysOriginalMixedDensityProductIntegrability183.original_mixed_densities_product_integrable
      v hv n).1
  have hA0 : (∫ th, A th ∂μ) = 0 :=
    (CPhysOriginalMixedDensityCancellation185.original_mixed_densities_product_integrals_zero
      v hv n).1
  have hRQ : Integrable (fun th => R th + Q th) μ := hR.add hQ
  have h2A : Integrable (fun th => 2 * A th) μ := hA.const_mul 2
  have hS : Integrable S μ := by
    rw [hpoint]
    exact hRQ.add h2A
  have hRnn (th : ℝ × ℝ) : 0 ≤ R th :=
    CPhysOriginalRadialProfileSquareIntegrable118.square_nonneg _
  have hQnn (th : ℝ × ℝ) : 0 ≤ Q th :=
    CPhysOriginalRadialProfileSquareIntegrable118.square_nonneg _
  have hRQnn (th : ℝ × ℝ) : 0 ≤ R th + Q th := add_nonneg (hRnn th) (hQnn th)
  have hSnn (th : ℝ × ℝ) : 0 ≤ S th :=
    CPhysOriginalRadialProfileSquareIntegrable118.square_nonneg _
  have hi : (∫ th, S th ∂μ) = ∫ th, R th + Q th ∂μ := by
    rw [hpoint, integral_add hRQ h2A, integral_const_mul, hA0, mul_zero, add_zero]
  have hp : (∫⁻ th, ENNReal.ofReal (S th) ∂μ) =
      ∫⁻ th, ENNReal.ofReal (R th + Q th) ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hS (Filter.Eventually.of_forall hSnn), hi,
      ofReal_integral_eq_lintegral_ofReal hRQ (Filter.Eventually.of_forall hRQnn)]
  rw [lintegral_prod (fun th : ℝ × ℝ => ENNReal.ofReal (S th))
      (ENNReal.measurable_ofReal.comp_aemeasurable hS.aestronglyMeasurable.aemeasurable),
    lintegral_prod (fun th : ℝ × ℝ => ENNReal.ofReal (R th + Q th))
      (ENNReal.measurable_ofReal.comp_aemeasurable
        hRQ.aestronglyMeasurable.aemeasurable)] at hp
  refine hp.trans (lintegral_congr_ae ?_)
  filter_upwards [hR.prod_right_ae] with t hRt
  have hsplit : (fun h : ℝ => ENNReal.ofReal (R (t, h) + Q (t, h))) =
      fun h : ℝ => ENNReal.ofReal (R (t, h)) + ENNReal.ofReal (Q (t, h)) := by
    funext h
    exact ENNReal.ofReal_add (hRnn (t, h)) (hQnn (t, h))
  have hm : AEMeasurable (fun h : ℝ => ENNReal.ofReal (R (t, h)))
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hRt.aestronglyMeasurable.aemeasurable
  rw [hsplit, lintegral_add_left' hm]
  rfl

end CPhysOriginalCombinedOutputSquareSplit216
