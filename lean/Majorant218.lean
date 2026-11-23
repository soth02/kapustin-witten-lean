import KerRealPompeiuDisk789
import KerRealConjCutoffDbar217
import CutoffL217

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealCutoffDbarMajorant218
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation
open KerRealStep5RowA7PompeiuZeroDisk789
open scoped ContDiff

theorem cutoff_dbar_majorant218 (η : ℝ → ℝ) (L : ℝ)
    (hη : ContDiff ℝ (∞ : WithTop ℕ∞) η)
    (h0 : ∀ t : ℝ, 1 ≤ t → η t = 0)
    (hrange : ∀ t : ℝ, 0 ≤ η t ∧ η t ≤ 1)
    (hd0 : ∀ t : ℝ, (t ≤ 1 / 2 ∨ 1 ≤ t) → deriv η t = 0)
    (hL : ∀ t : ℝ, |deriv η t| ≤ L)
    (b c : SpatialPoint → PairValue) (hb : PairSmooth b)
    (a y K : ℝ) (hy : 0 < y) (hK : 0 ≤ K)
    (hQ : ∀ x w : ℝ,
      ‖(((pairDerivative b 0 ![x, w, y] 0 + pairDerivative b 1 ![x, w, y] 1 : ℂ) +
          Complex.I * (pairDerivative b 0 ![x, w, y] 1 - pairDerivative b 1 ![x, w, y] 0 : ℝ)) / 2) /
          ((x : ℂ) - Complex.I * (w : ℂ) - (a : ℂ))‖ ≤ K * ‖c ![x, w, y]‖)
    (ζ : ℂ) :
    ‖(ζ - (a : ℂ))⁻¹ *
      ((fderiv ℝ (fun ξ : ℂ => (starRingEnd ℂ) ((η (planeRadius a ξ / y) : ℂ) *
            ((b ![ξ.re, ξ.im, y] 0 : ℂ) + Complex.I * (b ![ξ.re, ξ.im, y] 1 : ℂ)))) ζ 1 +
        Complex.I * fderiv ℝ (fun ξ : ℂ => (starRingEnd ℂ) ((η (planeRadius a ξ / y) : ℂ) *
            ((b ![ξ.re, ξ.im, y] 0 : ℂ) + Complex.I * (b ![ξ.re, ξ.im, y] 1 : ℂ)))) ζ Complex.I) / 2)‖ ≤
      (Metric.ball (a : ℂ) y).indicator
        (fun ξ : ℂ => K * ‖c ![ξ.re, ξ.im, y]‖ + L / y ^ 2 * ‖b ![ξ.re, ξ.im, y]‖) ζ := by
  classical
  have hLn : 0 ≤ L := le_trans (abs_nonneg _) (hL 0)
  have hpos : ∀ ξ : ℂ, 0 ≤ K * ‖c ![ξ.re, ξ.im, y]‖ + L / y ^ 2 * ‖b ![ξ.re, ξ.im, y]‖ := by
    intro ξ
    positivity
  by_cases hz : ζ = (a : ℂ)
  · subst ζ
    simp only [sub_self, inv_zero, zero_mul, norm_zero]
    exact Set.indicator_nonneg (fun ξ _ => hpos ξ) _
  have hn : ζ - (a : ℂ) ≠ 0 := sub_ne_zero.mpr hz
  let χ : ℂ → ℝ := fun ξ => η (planeRadius a ξ / y)
  have hχ : DifferentiableAt ℝ χ ζ := by
    have hrad : DifferentiableAt ℝ (fun ξ : ℂ => planeRadius a ξ) ζ := by
      exact (differentiableAt_id.sub_const (a : ℂ)).norm ℂ hn
    exact (hη.differentiable (by simp)).differentiableAt.comp ζ
      (by simpa only [div_eq_mul_inv] using hrad.mul_const y⁻¹)
  have he : (ζ.re : ℂ) + Complex.I * (ζ.im : ℂ) = ζ := by
    simpa only [mul_comm Complex.I] using Complex.re_add_im ζ
  have hid := KerRealConjCutoffDbar217.conj_cutoff_dbar217 χ b hb a y ζ.re ζ.im hy (he.symm ▸ hχ)
  simp only [he] at hid
  rw [hid, RCLike.norm_conj]
  let A : ℂ := (((pairDerivative b 0 ![ζ.re, ζ.im, y] 0 + pairDerivative b 1 ![ζ.re, ζ.im, y] 1 : ℂ) +
    Complex.I * (pairDerivative b 0 ![ζ.re, ζ.im, y] 1 - pairDerivative b 1 ![ζ.re, ζ.im, y] 0 : ℝ)) / 2) /
    ((ζ.re : ℂ) - Complex.I * (ζ.im : ℂ) - (a : ℂ))
  let Q : ℂ := ((((deriv (fun s : ℝ => χ ((s : ℂ) + Complex.I * (ζ.im : ℂ))) ζ.re : ℝ) : ℂ) -
    Complex.I * ((deriv (fun s : ℝ => χ ((ζ.re : ℂ) + Complex.I * (s : ℂ))) ζ.im : ℝ) : ℂ)) / 2) /
    ((ζ.re : ℂ) - Complex.I * (ζ.im : ℂ) - (a : ℂ))
  let B : ℂ := (b ![ζ.re, ζ.im, y] 0 : ℂ) + Complex.I * (b ![ζ.re, ζ.im, y] 1 : ℂ)
  change ‖(χ ζ : ℂ) * A + Q * B‖ ≤ _
  have hder : HasDerivAt η (deriv η (planeRadius a ζ / y)) (planeRadius a ζ / y) :=
    ((hη.differentiable (by simp)).differentiableAt).hasDerivAt
  have hzero (hd : deriv η (planeRadius a ζ / y) = 0) : Q = 0 := by
    exact KerRealCutoffFieldL217.cutoff_field_zero217 η a ζ.re ζ.im y
      (he.symm ▸ hn) (by simpa only [he, hd] using hder)
  by_cases hr : planeRadius a ζ < y
  · have hmem : ζ ∈ Metric.ball (a : ℂ) y := by
      simpa only [Metric.mem_ball, dist_eq_norm, planeRadius] using hr
    rw [Set.indicator_of_mem hmem]
    have ht : ‖(χ ζ : ℂ) * A‖ ≤ K * ‖c ![ζ.re, ζ.im, y]‖ := by
      calc
        ‖(χ ζ : ℂ) * A‖ = |χ ζ| * ‖A‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right (by
          rw [abs_of_nonneg (hrange _).1]; exact (hrange _).2) (norm_nonneg _)
        _ ≤ K * ‖c ![ζ.re, ζ.im, y]‖ := by simpa only [one_mul] using hQ ζ.re ζ.im
    have hq : ‖Q * B‖ ≤ L / y ^ 2 * ‖b ![ζ.re, ζ.im, y]‖ := by
      by_cases hh : y / 2 ≤ planeRadius a ζ
      · exact KerRealCutoffFieldL217.cutoff_field_bound_L217 η _ a ζ.re ζ.im y L _ hy
          (by simpa only [he] using hh) (by simpa only [he] using hder) (hL _)
      · have hd : deriv η (planeRadius a ζ / y) = 0 := hd0 _ (Or.inl (by
          apply (div_le_iff₀ hy).mpr
          linarith [lt_of_not_ge hh]))
        rw [hzero hd, zero_mul, norm_zero]
        positivity
    exact le_trans (norm_add_le _ _) (add_le_add ht hq)
  · have hge : y ≤ planeRadius a ζ := le_of_not_gt hr
    have ht : 1 ≤ planeRadius a ζ / y := (le_div_iff₀ hy).mpr (by simpa using hge)
    have hd := hd0 _ (Or.inr ht)
    have hc : χ ζ = 0 := h0 _ ht
    rw [hc, Complex.ofReal_zero, zero_mul, hzero hd, zero_mul, add_zero, norm_zero]
    exact Set.indicator_nonneg (fun ξ _ => hpos ξ) _


end KerRealCutoffDbarMajorant218
