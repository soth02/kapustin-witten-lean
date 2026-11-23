import KerRealEvenSixElimination1231

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealEvenSixEliminationImporter1231
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set KerRealEvenSixDefectSmoothness1227
open KerRealEvenSixElimination1231
open scoped ContDiff ENNReal Topology

theorem whole_type :
    ∀ (hz : ZeroVerticalConstant) (d : Data) (f : Field),
      PairSmooth (horizontalDefect f) → PairSmooth (weightedDefect d f) →
      VerticalZero (horizontalDefect f) → VerticalZero (weightedDefect d f) →
      BottomTests (horizontalDefect f) → BottomTests (weightedDefect d f) →
      FourIdentities d f := elimination_join1231

theorem vertical_body (F : SpatialPoint → PairValue) :
    VerticalZero F = (∀ z ∈ spatialH, ∀ k : Fin 2,
      spatialCoordDeriv (fun q => F q k) z 2 = 0) := rfl

theorem bottom_body (F : SpatialPoint → PairValue) :
    BottomTests F = (∀ (k : Fin 2) (test : (Fin 2 → ℝ) → ℝ),
      ContDiff ℝ (∞ : WithTop ℕ∞) test → HasCompactSupport test →
      Tendsto (fun y : ℝ => ∫ q, F ![q 0,q 1,y] k * test q)
        (nhdsWithin 0 (Ioi 0)) (nhds 0)) := rfl

theorem four_body (d : Data) (f : Field) :
    FourIdentities d f = (∀ z ∈ spatialH,
      co 2 0 f z = pairDerivative (phi f) 1 z 0 + pairDerivative (phi f) 0 z 1 ∧
      co 2 1 f z = -pairDerivative (phi f) 0 z 0 + pairDerivative (phi f) 1 z 1 ∧
      co 2 4 f z = -Real.sqrt 2*(weight d z)⁻¹*(polyP d z*phi f z 0-polyQ z*phi f z 1) ∧
      co 2 5 f z = -Real.sqrt 2*(weight d z)⁻¹*(polyQ z*phi f z 0+polyP d z*phi f z 1)) := rfl

theorem horizontal_body (f : Field) : horizontalDefect f =
    (fun z => pair
      (co 2 0 f z - (pairDerivative (phi f) 1 z 0 + pairDerivative (phi f) 0 z 1))
      (co 2 1 f z - (-pairDerivative (phi f) 0 z 0 + pairDerivative (phi f) 1 z 1))) := rfl

theorem weighted_body (d : Data) (f : Field) : weightedDefect d f =
    (fun z => pair
      (weight d z * ((Real.sqrt 2)⁻¹ * co 2 4 f z) +
        polyP d z * phi f z 0 - polyQ z * phi f z 1)
      (weight d z * ((Real.sqrt 2)⁻¹ * co 2 5 f z) +
        polyQ z * phi f z 0 + polyP d z * phi f z 1)) := rfl

theorem guarded_consumer (hz : ZeroVerticalConstant) (d : Data)
    (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (hphi : PairSmooth (phi f))
    (hhv : VerticalZero (horizontalDefect f)) (hwv : VerticalZero (weightedDefect d f))
    (hhb : BottomTests (horizontalDefect f)) (hwb : BottomTests (weightedDefect d f)) :
    FourIdentities d f := by
  have h := defect_smoothness1227 d hs f hf hphi
  exact elimination_join1231 hz d f h.1 h.2 hhv hwv hhb hwb

end KerRealEvenSixEliminationImporter1231
