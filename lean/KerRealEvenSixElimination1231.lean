import KerRealEvenSixDefectSmoothness1227
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealEvenSixElimination1231
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set KerRealEvenSixDefectSmoothness1227
open scoped ContDiff ENNReal Topology

def VerticalZero (F : SpatialPoint → PairValue) : Prop :=
  ∀ z ∈ spatialH, ∀ k : Fin 2, spatialCoordDeriv (fun q => F q k) z 2 = 0

def BottomTests (F : SpatialPoint → PairValue) : Prop :=
  ∀ (k : Fin 2) (test : (Fin 2 → ℝ) → ℝ),
    ContDiff ℝ (∞ : WithTop ℕ∞) test → HasCompactSupport test →
    Tendsto (fun y : ℝ => ∫ q, F ![q 0,q 1,y] k * test q)
      (nhdsWithin 0 (Ioi 0)) (nhds 0)

def FourIdentities (d : Data) (f : Field) : Prop :=
  ∀ z ∈ spatialH,
    co 2 0 f z = pairDerivative (phi f) 1 z 0 + pairDerivative (phi f) 0 z 1 ∧
    co 2 1 f z = -pairDerivative (phi f) 0 z 0 + pairDerivative (phi f) 1 z 1 ∧
    co 2 4 f z = -Real.sqrt 2*(weight d z)⁻¹*(polyP d z*phi f z 0-polyQ z*phi f z 1) ∧
    co 2 5 f z = -Real.sqrt 2*(weight d z)⁻¹*(polyQ z*phi f z 0+polyP d z*phi f z 1)

def EliminationJoin1224 : Prop :=
  ∀ (hz : ZeroVerticalConstant) (d : Data) (f : Field),
    PairSmooth (horizontalDefect f) → PairSmooth (weightedDefect d f) →
    VerticalZero (horizontalDefect f) → VerticalZero (weightedDefect d f) →
    BottomTests (horizontalDefect f) → BottomTests (weightedDefect d f) →
    FourIdentities d f

theorem weighted_recover (W s x A : ℝ) (hW : W ≠ 0) (hs : s ≠ 0)
    (h : W * (s⁻¹ * x) + A = 0) : x = -s * W⁻¹ * A := by
  field_simp [hW, hs] at h ⊢
  nlinarith only [h]

theorem elimination_join1231 : EliminationJoin1224 := by
  intro hz d f hhs hws hhv hwv hhb hwb
  have hh := hz 2 (horizontalDefect f) hhs hhv hhb
  have hw := hz 2 (weightedDefect d f) hws hwv hwb
  intro z hzmem
  have h0 := congrArg (fun v : PairValue => v 0) (hh z hzmem)
  have h1 := congrArg (fun v : PairValue => v 1) (hh z hzmem)
  have h4 := congrArg (fun v : PairValue => v 0) (hw z hzmem)
  have h5 := congrArg (fun v : PairValue => v 1) (hw z hzmem)
  change co 2 0 f z - (pairDerivative (phi f) 1 z 0 + pairDerivative (phi f) 0 z 1) = 0 at h0
  change co 2 1 f z - (-pairDerivative (phi f) 0 z 0 + pairDerivative (phi f) 1 z 1) = 0 at h1
  change weight d z * ((Real.sqrt 2)⁻¹ * co 2 4 f z) +
    polyP d z * phi f z 0 - polyQ z * phi f z 1 = 0 at h4
  change weight d z * ((Real.sqrt 2)⁻¹ * co 2 5 f z) +
    polyQ z * phi f z 0 + polyP d z * phi f z 1 = 0 at h5
  have hW : weight d z ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1, ?_, ?_⟩
  · apply weighted_recover (weight d z) (Real.sqrt 2) _ _ hW hs
    linarith only [h4]
  · apply weighted_recover (weight d z) (Real.sqrt 2) _ _ hW hs
    linarith only [h5]

end KerRealEvenSixElimination1231
