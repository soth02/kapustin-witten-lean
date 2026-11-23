import StrandPoint218
import KerRealDiskToPlane218
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealStrandSquaredPlane1634
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation
open MeasureTheory
open scoped ContDiff
theorem strand_squared_plane1634 (η : ℝ → ℝ) (L : ℝ)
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
          ((x : ℂ) - Complex.I * (w : ℂ) - (a : ℂ))‖ ≤ K * ‖c ![x, w, y]‖)
    (hbi : Integrable (fun q : Fin 2 → ℝ => ‖heightDivide 1 b ![q 0, q 1, y]‖ ^ 2))
    (hci : Integrable (fun q : Fin 2 → ℝ => ‖heightDivide 1 c ![q 0, q 1, y]‖ ^ 2)) :
    ‖b ![a, 0, y]‖ ^ 2 ≤
      (2 * y ^ 4 * K ^ 2 / Real.pi) *
        (∫ q : Fin 2 → ℝ, ‖heightDivide 1 c ![q 0, q 1, y]‖ ^ 2) +
      (2 * L ^ 2 / Real.pi) *
        (∫ q : Fin 2 → ℝ, ‖heightDivide 1 b ![q 0, q 1, y]‖ ^ 2) := by
  have hLn : 0 ≤ L := le_trans (abs_nonneg (deriv η 0)) (hL 0)
  have hβ : 0 ≤ L / y ^ 2 := div_nonneg hLn (sq_nonneg y)
  have hpt := KerRealStrandPointEvaluation218.strand_point_le_integral218
    η L hη h1 h0 hrange hd0 hL b c hb hc a y K hy hK hQ
  have hs := KerRealDiskToPlane218.disk_sq_le_plane218
    b c hb hc a y K (L / y ^ 2) ‖b ![a, 0, y]‖ hy hK hβ
    (norm_nonneg _) hbi hci hpt
  have hcoef : 2 * y ^ 4 * (L / y ^ 2) ^ 2 / Real.pi =
      2 * L ^ 2 / Real.pi := by
    field_simp [ne_of_gt hy]
    <;> ring
  rw [hcoef] at hs
  exact hs

end KerRealStrandSquaredPlane1634
