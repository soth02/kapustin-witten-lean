import PointAdapters218
import KerRealCauchyTransformRightInverse849
import KerRealPompeiuDisk789
import KerRealRadialCutoffSmooth218
import Majorant218

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealStrandPointEvaluation218
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation
open KerRealStep5RowA7PompeiuZeroDisk789
open MeasureTheory
open scoped ContDiff

theorem strand_point_le_integral218 (η : ℝ → ℝ) (L : ℝ)
    (hη : ContDiff ℝ (∞ : WithTop ℕ∞) η)
    (h1 : ∀ t : ℝ, t ≤ 1 / 2 → η t = 1)
    (h0 : ∀ t : ℝ, 1 ≤ t → η t = 0)
    (hrange : ∀ t : ℝ, 0 ≤ η t ∧ η t ≤ 1)
    (hd0 : ∀ t : ℝ, (t ≤ 1 / 2 ∨ 1 ≤ t) → deriv η t = 0)
    (hL : ∀ t : ℝ, |deriv η t| ≤ L)
    (b c : SpatialPoint → PairValue) (hb : PairSmooth b) (hc : PairSmooth c)
    (a y K : ℝ) (hy : 0 < y) (hK : 0 ≤ K)
    (hQ : ∀ x w : ℝ,
      ‖(((pairDerivative b 0 ![x, w, y] 0 + pairDerivative b 1 ![x, w, y] 1 : ℂ) +
          Complex.I * (pairDerivative b 0 ![x, w, y] 1 - pairDerivative b 1 ![x, w, y] 0 : ℝ)) / 2) /
          ((x : ℂ) - Complex.I * (w : ℂ) - (a : ℂ))‖ ≤ K * ‖c ![x, w, y]‖) :
    ‖b ![a, 0, y]‖ ≤ (Real.pi)⁻¹ * ∫ ξ in Metric.ball (a : ℂ) y,
      (K * ‖c ![ξ.re, ξ.im, y]‖ + L / y ^ 2 * ‖b ![ξ.re, ξ.im, y]‖) := by
  classical
  let Q : ℂ → ℂ := fun z => (starRingEnd ℂ) ((η (planeRadius a z / y) : ℂ) *
    ((b ![z.re, z.im, y] 0 : ℂ) + Complex.I * (b ![z.re, z.im, y] 1 : ℂ)))
  have hs : ContDiff ℝ (∞ : WithTop ℕ∞) Q := by
    exact Complex.conjCLE.contDiff.comp
      ((Complex.ofRealCLM.contDiff.comp
        (KerRealRadialCutoffSmooth218.radial_cutoff_contDiff218 η hη h1 a y hy)).mul
        (encoding_smooth218 b hb y hy))
  have hA : 0 < |a| + y + 1 := by have := abs_nonneg a; linarith
  obtain ⟨hi, he⟩ := KerRealCauchyTransformRightInverse849.supported_pompeiu
    Set.univ isOpen_univ (fun p : ℂ × ℝ => Q p.1) (|a| + y + 1) hA
    (hs.comp contDiff_fst).contDiffOn
    (fun z _ _ hz => cutoff_supported218 η h0 b a y hy z hz)
    (a : ℂ) 0 (Set.mem_univ _)
  let F : ℂ → ℂ := fun z => (z - (a : ℂ))⁻¹ *
    ((fderiv ℝ Q z 1 + Complex.I * fderiv ℝ Q z Complex.I) / 2)
  change Integrable F at hi
  change Q (a : ℂ) = -(Real.pi : ℂ)⁻¹ * ∫ z : ℂ, F z at he
  have hcenter : ‖Q (a : ℂ)‖ = ‖b ![a, 0, y]‖ := by
    have ht : η (planeRadius a (a : ℂ) / y) = 1 := by
      apply h1
      simp [planeRadius]
    simp only [Q, ht, Complex.ofReal_one, one_mul, RCLike.norm_conj,
      Complex.ofReal_re, Complex.ofReal_im, pair_norm218]
  let G : ℂ → ℝ := fun z => K * ‖c ![z.re, z.im, y]‖ + L / y ^ 2 * ‖b ![z.re, z.im, y]‖
  have hG : Continuous G := by
    exact (continuous_const.mul (slice_smooth218 c hc y hy).continuous.norm).add
      (continuous_const.mul (slice_smooth218 b hb y hy).continuous.norm)
  have hGi : IntegrableOn G (Metric.ball (a : ℂ) y) :=
    (hG.continuousOn.integrableOn_compact (isCompact_closedBall (a : ℂ) y)).mono_set
      Metric.ball_subset_closedBall
  have hbound : ∀ z : ℂ, ‖F z‖ ≤ (Metric.ball (a : ℂ) y).indicator G z := by
    intro z
    exact KerRealCutoffDbarMajorant218.cutoff_dbar_majorant218 η L hη h0 hrange hd0 hL
      b c hb a y K hy hK hQ z
  have hint : (∫ z : ℂ, ‖F z‖) ≤ ∫ z : ℂ in Metric.ball (a : ℂ) y, G z := by
    rw [← integral_indicator measurableSet_ball]
    exact integral_mono hi.norm (hGi.integrable_indicator measurableSet_ball) hbound
  have hpi : ‖-(Real.pi : ℂ)⁻¹‖ = (Real.pi)⁻¹ := by
    rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    ‖b ![a, 0, y]‖ = ‖Q (a : ℂ)‖ := hcenter.symm
    _ = (Real.pi)⁻¹ * ‖∫ z : ℂ, F z‖ := by rw [he, norm_mul, hpi]
    _ ≤ (Real.pi)⁻¹ * (∫ z : ℂ, ‖F z‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm F) (by positivity)
    _ ≤ (Real.pi)⁻¹ * (∫ z : ℂ in Metric.ball (a : ℂ) y, G z) :=
      mul_le_mul_of_nonneg_left hint (by positivity)

end KerRealStrandPointEvaluation218
