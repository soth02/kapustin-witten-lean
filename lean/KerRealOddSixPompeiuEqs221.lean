import KerRealOddSixRawRows205
import KerRealEvenSixPolynomialAdapter1226

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealOddSixPompeiuEqs221
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWE3HExt146 KWTargetApproximation
open scoped ContDiff Topology

theorem odd6_pompeiu_equations221 (d : Data) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH)
    (hker : Hpt d (decode (proj 4 f)) z = 0) :
    pairDerivative (oddB f) 2 z =
        (Real.sqrt 2 * (weight d z)⁻¹) • conjugateProduct d (oddK f z) z ∧
      (pairDerivative (oddB f) 0 z 0 + pairDerivative (oddB f) 1 z 1 =
          Real.sqrt 2 * (weight d z)⁻¹ *
            (polyP d z * oddC f z 1 - polyQ z * oddC f z 0) ∧
        pairDerivative (oddB f) 0 z 1 - pairDerivative (oddB f) 1 z 0 =
          -Real.sqrt 2 * (weight d z)⁻¹ *
            (polyP d z * oddC f z 0 + polyQ z * oddC f z 1)) := by
  have rows := (KerRealOddSixRawRows205.hpt_eq_zero_iff_residuals_odd6205 d f hf z hz).mp hker
  dsimp only at rows
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := rows
  obtain ⟨hp, hq⟩ := KerRealEvenSixPolynomialAdapter1226.polynomial_adapter1226 d z
  rw [hp, hq] at e3 e4 e5 e6
  constructor
  · ext k
    fin_cases k
    · change spatialCoordDeriv (co 4 0 f) z 2 = _
      change spatialCoordDeriv (co 4 0 f) z 2 =
        (Real.sqrt 2 * (weight d z)⁻¹) *
          (polyP d z * co 4 4 f z + polyQ z * co 4 5 f z)
      linear_combination e4
    · change spatialCoordDeriv (co 4 1 f) z 2 = _
      change spatialCoordDeriv (co 4 1 f) z 2 =
        (Real.sqrt 2 * (weight d z)⁻¹) *
          (polyP d z * co 4 5 f z - polyQ z * co 4 4 f z)
      linear_combination -e3
  · constructor
    · change spatialCoordDeriv (co 4 0 f) z 0 + spatialCoordDeriv (co 4 1 f) z 1 =
        Real.sqrt 2 * (weight d z)⁻¹ *
          (polyP d z * co 4 3 f z - polyQ z * co 4 2 f z)
      linear_combination e6
    · change spatialCoordDeriv (co 4 1 f) z 0 - spatialCoordDeriv (co 4 0 f) z 1 =
        -Real.sqrt 2 * (weight d z)⁻¹ *
          (polyP d z * co 4 2 f z + polyQ z * co 4 3 f z)
      linear_combination e5

end KerRealOddSixPompeiuEqs221
