import KerRealPompeiuAxis779

set_option autoImplicit false
noncomputable section
namespace KerRealStep5RowA7PompeiuZero779
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation

theorem height_le_strandRadius (a : ℝ) (z : SpatialPoint) (hz : z ∈ spatialH) :
    z 2 ≤ strandRadius a z := by
  unfold strandRadius
  apply (Real.le_sqrt hz.le (by positivity)).mpr
  nlinarith [sq_nonneg (z 0 - a), sq_nonneg (z 1)]

theorem conjugate_factor_norm_le (a : ℝ) (z : SpatialPoint) :
    ‖(z 0 : ℂ) - Complex.I * (z 1 : ℂ) - (a : ℂ)‖ ≤ strandRadius a z := by
  rw [Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, mul_zero, sub_zero, zero_sub]
  nlinarith [sq_nonneg (z 2)]

theorem inverse_weight_other_radius (a M : ℝ) (weight : SpatialPoint → ℝ)
    (hw : WeightBound a M weight) (z : SpatialPoint) (hz : z ∈ spatialH) :
    (weight z)⁻¹ * strandRadius (-a) z ≤ Real.exp M / (z 2) ^ 2 := by
  have hy : 0 < z 2 := hz
  have hR := strandRadius_pos (-a) z hz
  have hwpos := weight_pos a M weight hw z hz
  have he : Real.exp M * Real.exp (-M) = 1 := by rw [← Real.exp_add]; simp
  have hlower : z 2 * strandRadius a z * strandRadius (-a) z ≤ Real.exp M * weight z := by
    calc
      _ = (Real.exp M * Real.exp (-M)) *
          (z 2 * strandRadius a z * strandRadius (-a) z) := by rw [he]; ring
      _ = Real.exp M * (Real.exp (-M) * z 2 * strandRadius a z * strandRadius (-a) z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw.2.2 z hz).1 (Real.exp_pos M).le
  have hprod : z 2 * z 2 * strandRadius (-a) z ≤ Real.exp M * weight z := by
    exact le_trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (height_le_strandRadius a z hz) hy.le) hR.le) hlower
  rw [mul_comm, ← div_eq_mul_inv, div_le_div_iff₀ hwpos (sq_pos_of_pos hy)]
  simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using hprod

theorem weightBound_neg (a M : ℝ) (weight : SpatialPoint → ℝ)
    (hw : WeightBound a M weight) : WeightBound (-a) M weight := by
  refine ⟨hw.1, hw.2.1, ?_⟩
  intro z hz
  simpa only [neg_neg, mul_assoc, mul_left_comm, mul_comm] using hw.2.2 z hz

theorem inverse_weight_strand_radii (a M : ℝ) (weight : SpatialPoint → ℝ)
    (hw : WeightBound a M weight) (z : SpatialPoint) (hz : z ∈ spatialH) :
    (weight z)⁻¹ * strandRadius (-a) z ≤ Real.exp M / (z 2) ^ 2 ∧
    (weight z)⁻¹ * strandRadius a z ≤ Real.exp M / (z 2) ^ 2 := by
  constructor
  · exact inverse_weight_other_radius a M weight hw z hz
  · simpa only [neg_neg] using
      inverse_weight_other_radius (-a) M weight (weightBound_neg a M weight hw) z hz

theorem source_factor_bound (a M : ℝ) (weight : SpatialPoint → ℝ)
    (hw : WeightBound a M weight) (z : SpatialPoint) (hz : z ∈ spatialH) :
    (weight z)⁻¹ * ‖(z 0 : ℂ) - Complex.I * (z 1 : ℂ) - (-a : ℝ)‖ ≤
      Real.exp M / (z 2) ^ 2 := by
  exact le_trans (mul_le_mul_of_nonneg_left (conjugate_factor_norm_le (-a) z)
    (inv_nonneg.mpr (weight_pos a M weight hw z hz).le))
    (inverse_weight_other_radius a M weight hw z hz)

theorem rotated_pair_norm (u : PairValue) :
    ‖(u 1 : ℂ) - Complex.I * (u 0 : ℂ)‖ = ‖u‖ := by
  rw [Complex.norm_def, EuclideanSpace.norm_eq]
  congr 1
  simp [Complex.normSq_apply, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, pow_two]
  ring

/-- Exact cancellation, only away from the denominator's zero. This identity is
algebraic and is valid also at height zero when the denominator is nonzero. -/
theorem source_quotient_eq (d : Data) (weight : SpatialPoint → ℝ)
    (c : SpatialPoint → PairValue) (z : SpatialPoint)
    (hne : (z 0 : ℂ) - Complex.I * (z 1 : ℂ) - (d.a : ℂ) ≠ 0) :
    ((Real.sqrt 2 * (weight z)⁻¹ : ℝ) *
        ((polyP d z : ℂ) - Complex.I * (polyQ z : ℂ)) *
        ((c z 1 : ℂ) - Complex.I * (c z 0 : ℂ))) /
        ((z 0 : ℂ) - Complex.I * (z 1 : ℂ) - (d.a : ℂ)) =
      (Real.sqrt 2 * (weight z)⁻¹ : ℝ) *
        ((z 0 : ℂ) - Complex.I * (z 1 : ℂ) + (d.a : ℂ)) *
        ((c z 1 : ℂ) - Complex.I * (c z 0 : ℂ)) := by
  rw [conjugate_polynomial_factor]
  apply (div_eq_iff hne).mpr
  ring

/-- Bound for the quotient of 2∂z b's literal source by the positive-strand factor.
The factor 1/2 in ∂z is deliberately not hidden in this statement. -/
theorem source_quotient_bound (d : Data) (M : ℝ) (weight : SpatialPoint → ℝ)
    (hw : WeightBound d.a M weight) (c : SpatialPoint → PairValue) (z : SpatialPoint)
    (hz : z ∈ spatialH)
    (hne : (z 0 : ℂ) - Complex.I * (z 1 : ℂ) - (d.a : ℂ) ≠ 0) :
    ‖((Real.sqrt 2 * (weight z)⁻¹ : ℝ) *
        ((polyP d z : ℂ) - Complex.I * (polyQ z : ℂ)) *
        ((c z 1 : ℂ) - Complex.I * (c z 0 : ℂ))) /
        ((z 0 : ℂ) - Complex.I * (z 1 : ℂ) - (d.a : ℂ))‖ ≤
      Real.sqrt 2 * (Real.exp M / (z 2) ^ 2) * ‖c z‖ := by
  rw [source_quotient_eq d weight c z hne, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (inv_nonneg.mpr (weight_pos d.a M weight hw z hz).le)), rotated_pair_norm]
  have hb := source_factor_bound d.a M weight hw z hz
  simp only [Complex.ofReal_neg, sub_neg_eq_add] at hb
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg 2))
      (norm_nonneg (c z))

theorem horizontal_quotient_bound (d : Data) (M : ℝ) (weight : SpatialPoint → ℝ)
    (hw : WeightBound d.a M weight) (b c : SpatialPoint → PairValue)
    (z : SpatialPoint) (hz : z ∈ spatialH)
    (hne : (z 0 : ℂ) - Complex.I * (z 1 : ℂ) - (d.a : ℂ) ≠ 0)
    (h : pairDerivative b 0 z 0 + pairDerivative b 1 z 1 =
        Real.sqrt 2 * (weight z)⁻¹ * (polyP d z * c z 1 - polyQ z * c z 0) ∧
      pairDerivative b 0 z 1 - pairDerivative b 1 z 0 =
        -Real.sqrt 2 * (weight z)⁻¹ * (polyP d z * c z 0 + polyQ z * c z 1)) :
    ‖((pairDerivative b 0 z 0 + pairDerivative b 1 z 1 : ℂ) +
        Complex.I * (pairDerivative b 0 z 1 - pairDerivative b 1 z 0 : ℝ)) /
        ((z 0 : ℂ) - Complex.I * (z 1 : ℂ) - (d.a : ℂ))‖ ≤
      Real.sqrt 2 * (Real.exp M / (z 2) ^ 2) * ‖c z‖ := by
  rw [horizontal_complex d weight b c z h]
  exact source_quotient_bound d M weight hw c z hz hne

end KerRealStep5RowA7PompeiuZero779
