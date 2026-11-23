import KerRealPompeiuHeight789

/-! The literal local ingredients for the Euclidean-disk estimate.
No point-evaluation or Cauchy-Pompeiu integral formula is asserted here. -/
set_option autoImplicit false
noncomputable section
namespace KerRealStep5RowA7PompeiuZeroDisk789
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation
open MeasureTheory Set
open KerRealStep5RowA7PompeiuZero779

/-- Required glue from the recorded strands_constant binding. The unrecorded
779 strand_constants theorem is not referenced. No new mathematical scope is
claimed for this existential repackaging. -/
theorem strand_constants_height_one (d : Data) (weight : SpatialPoint → ℝ)
    (b K : SpatialPoint → PairValue) (hb : PairSmooth b)
    (hv : ∀ z ∈ spatialH, pairDerivative b 2 z =
      (Real.sqrt 2 * (weight z)⁻¹) • conjugateProduct d (K z) z) :
    ∃ bp bm : PairValue, ∀ y : ℝ, 0 < y →
      b ![d.a, 0, y] = bp ∧ b ![-d.a, 0, y] = bm := by
  refine ⟨b ![d.a, 0, 1], b ![-d.a, 0, 1], ?_⟩
  intro y hy
  exact strands_constant d weight b K hb hv y 1 hy zero_lt_one

/-- An actual Euclidean disk, expressed by its quadratic form. -/
theorem euclidean_disk_cartesian (a x w y : ℝ) (hy : 0 < y) :
    (x : ℂ) + Complex.I * (w : ℂ) ∈ Metric.ball (a : ℂ) y ↔
      (x - a) ^ 2 + w ^ 2 < y ^ 2 := by
  rw [Metric.mem_ball, dist_eq_norm]
  change planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)) < y ↔ _
  rw [planeRadius_cartesian, Real.sqrt_lt' hy]

/-- Norm dictionary for b=b₀+i b₁, derived from the recorded Euclidean
rotated-pair supplier. -/
theorem pair_complex_norm (u : PairValue) :
    ‖(u 0 : ℂ) + Complex.I * (u 1 : ℂ)‖ = ‖u‖ := by
  have he : (u 0 : ℂ) + Complex.I * (u 1 : ℂ) =
      Complex.I * ((u 1 : ℂ) - Complex.I * (u 0 : ℂ)) := by
    apply Complex.ext <;> simp
  rw [he, norm_mul, Complex.norm_I, one_mul, rotated_pair_norm]

/-- The accepted quotient estimate, normalized for ∂ζ rather than 2∂ζ.
The two signed horizontal equalities are kept literally. At the center the
quotient is Lean's totalized value zero; this is not a removability claim. -/
theorem horizontal_half_quotient_bound (d : Data) (M : ℝ) (weight : SpatialPoint → ℝ)
    (hw : WeightBound d.a M weight) (b c : SpatialPoint → PairValue)
    (z : SpatialPoint) (hz : z ∈ spatialH)
    (h : pairDerivative b 0 z 0 + pairDerivative b 1 z 1 =
        Real.sqrt 2 * (weight z)⁻¹ * (polyP d z * c z 1 - polyQ z * c z 0) ∧
      pairDerivative b 0 z 1 - pairDerivative b 1 z 0 =
        -Real.sqrt 2 * (weight z)⁻¹ * (polyP d z * c z 0 + polyQ z * c z 1)) :
    ‖(((pairDerivative b 0 z 0 + pairDerivative b 1 z 1 : ℂ) +
        Complex.I * (pairDerivative b 0 z 1 - pairDerivative b 1 z 0 : ℝ)) / 2) /
        ((z 0 : ℂ) - Complex.I * (z 1 : ℂ) - (d.a : ℂ))‖ ≤
      (Real.sqrt 2 / 2) * (Real.exp M / (z 2) ^ 2) * ‖c z‖ := by
  by_cases hne : (z 0 : ℂ) - Complex.I * (z 1 : ℂ) - (d.a : ℂ) = 0
  · rw [hne, div_zero, norm_zero]
    positivity
  · have hb := horizontal_quotient_bound d M weight hw b c z hz hne h
    have he (N D : ℂ) : (N / 2) / D = (N / D) / 2 := by ring
    rw [he, norm_div, Complex.norm_two]
    linarith

/-- The cutoff term that occurs in the written Pompeiu formula, including
the actual Euclidean PairValue norm. -/
theorem cutoff_field_bound (η : ℝ → ℝ) (η' a x w y : ℝ) (u : PairValue)
    (hy : 0 < y)
    (hr : y / 2 ≤ planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)))
    (hη : HasDerivAt η η' (planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)) / y))
    (hηbound : |η'| ≤ 4) :
    ‖(((((deriv (fun s : ℝ => η (planeRadius a ((s : ℂ) + Complex.I * (w : ℂ)) / y)) x : ℝ) : ℂ) -
        Complex.I * ((deriv (fun s : ℝ => η (planeRadius a ((x : ℂ) + Complex.I * (s : ℂ)) / y)) w : ℝ) : ℂ)) / 2) /
        ((x : ℂ) - Complex.I * (w : ℂ) - (a : ℂ))) *
      ((u 0 : ℂ) + Complex.I * (u 1 : ℂ))‖ ≤ (4 / y ^ 2) * ‖u‖ := by
  have hrpos : 0 < planeRadius a ((x : ℂ) + Complex.I * (w : ℂ)) := by linarith
  have h : (x : ℂ) + Complex.I * (w : ℂ) - (a : ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt hrpos)
  rw [cutoff_quotient_eq η η' a x w y h hη, norm_mul, pair_complex_norm]
  exact mul_le_mul_of_nonneg_right (cutoff_coefficient_bound η' a x w y hy hr hηbound)
    (norm_nonneg u)

end KerRealStep5RowA7PompeiuZeroDisk789
