import KerRealStrandSquaredPlane1634
import KerRealPompeiuDisk789
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealPositiveStrand1636
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation
open MeasureTheory
open scoped ContDiff
theorem positive_strand_bound1636 (η : ℝ → ℝ) (L : ℝ)
    (hη : ContDiff ℝ (∞ : WithTop ℕ∞) η)
    (h1 : ∀ t : ℝ, t ≤ 1 / 2 → η t = 1)
    (h0 : ∀ t : ℝ, 1 ≤ t → η t = 0)
    (hrange : ∀ t : ℝ, 0 ≤ η t ∧ η t ≤ 1)
    (hd0 : ∀ t : ℝ, (t ≤ 1 / 2 ∨ 1 ≤ t) → deriv η t = 0)
    (hL : ∀ t : ℝ, |deriv η t| ≤ L)
    (b c : SpatialPoint → PairValue) (hb : PairSmooth b) (hc : PairSmooth c)
    (d : Data) (M : ℝ) (weight : SpatialPoint → ℝ)
    (hw : WeightBound d.a M weight) (y : ℝ) (hy : 0 < y)
    (hhor : ∀ z ∈ spatialH,
      pairDerivative b 0 z 0 + pairDerivative b 1 z 1 =
        Real.sqrt 2 * (weight z)⁻¹ * (polyP d z * c z 1 - polyQ z * c z 0) ∧
      pairDerivative b 0 z 1 - pairDerivative b 1 z 0 =
        -Real.sqrt 2 * (weight z)⁻¹ * (polyP d z * c z 0 + polyQ z * c z 1))
    (hbi : Integrable (fun q : Fin 2 → ℝ => ‖heightDivide 1 b ![q 0, q 1, y]‖ ^ 2))
    (hci : Integrable (fun q : Fin 2 → ℝ => ‖heightDivide 1 c ![q 0, q 1, y]‖ ^ 2)) :
    ‖b ![d.a, 0, y]‖ ^ 2 ≤
      (Real.exp (2 * M) / Real.pi) *
        (∫ q : Fin 2 → ℝ, ‖heightDivide 1 c ![q 0, q 1, y]‖ ^ 2) +
      (2 * L ^ 2 / Real.pi) *
        (∫ q : Fin 2 → ℝ, ‖heightDivide 1 b ![q 0, q 1, y]‖ ^ 2) := by
  have hK : 0 ≤ (Real.sqrt 2 / 2) * (Real.exp M / y ^ 2) := by positivity
  have hQ := fun (x w : ℝ) =>
    KerRealStep5RowA7PompeiuZeroDisk789.horizontal_half_quotient_bound
      d M weight hw b c ![x, w, y] (by simpa [spatialH] using hy)
      (hhor ![x, w, y] (by simpa [spatialH] using hy))
  have hs := KerRealStrandSquaredPlane1634.strand_squared_plane1634
    η L hη h1 h0 hrange hd0 hL b c hb hc d.a y
    ((Real.sqrt 2 / 2) * (Real.exp M / y ^ 2)) hy hK
    (by intro x w; simpa using hQ x w) hbi hci
  have hcoef : 2 * y ^ 4 * ((Real.sqrt 2 / 2) * (Real.exp M / y ^ 2)) ^ 2 /
      Real.pi = Real.exp (2 * M) / Real.pi := by
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show Real.exp (2 * M) = Real.exp M ^ 2 by rw [two_mul, Real.exp_add]; ring]
    field_simp [ne_of_gt hy]
    <;> ring
  rw [hcoef] at hs
  exact hs
end KerRealPositiveStrand1636
