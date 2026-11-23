import KerRealPompeiuDisk789

set_option autoImplicit false
noncomputable section
namespace KerRealPompeiuPointEvaluation792
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWTargetApproximation
open MeasureTheory Set

/-- Frozen target specification only. No proof of this proposition is supplied here. -/
noncomputable def StrandValueSqLeMajorant : Prop :=
  ∀ (d : Data), 0 < d.a → ∀ (M : ℝ) (weight : SpatialPoint → ℝ),
    WeightBound d.a M weight → ∀ b c K : SpatialPoint → PairValue,
    PairSmooth b → PairSmooth c → PairSmooth K →
    MemLp (heightDivide 1 b) 2 spatialMeasure →
    MemLp (heightDivide 1 c) 2 spatialMeasure →
    MemLp (heightDivide 1 K) 2 spatialMeasure →
    (∀ z ∈ spatialH, pairDerivative b 2 z =
      (Real.sqrt 2 * (weight z)⁻¹) • conjugateProduct d (K z) z) →
    (∀ z ∈ spatialH,
      pairDerivative b 0 z 0 + pairDerivative b 1 z 1 =
        Real.sqrt 2 * (weight z)⁻¹ * (polyP d z * c z 1 - polyQ z * c z 0) ∧
      pairDerivative b 0 z 1 - pairDerivative b 1 z 0 =
        -Real.sqrt 2 * (weight z)⁻¹ * (polyP d z * c z 0 + polyQ z * c z 1)) →
    ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
        ‖b ![s * d.a, 0, 1]‖ ^ 2 ≤
          (Real.exp (2 * M) / Real.pi) * (∫ q : Fin 2 → ℝ,
            ‖heightDivide 1 c ![q 0, q 1, y]‖ ^ 2) +
          (32 / Real.pi) * (∫ q : Fin 2 → ℝ,
            ‖heightDivide 1 b ![q 0, q 1, y]‖ ^ 2)

end KerRealPompeiuPointEvaluation792
