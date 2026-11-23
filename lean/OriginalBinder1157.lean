import LeafStatements1157
import A3SliceMeasure

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace BallMeanBinding1157

theorem original_height : H = KWA3SliceCore.spatialH := rfl
theorem original_measure : (volume : Measure P).restrict H = KWA3SliceMeasure.spatialMeasure := rfl

/-- Original-binder diagnostic; no proof of this Prop is supplied. -/
def OriginalMeanTarget : Prop := ∀ (h : KWA3StaticSlices.SpatialPoint → ℝ),
  ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) h KWA3SliceCore.spatialH →
  (∀ z ∈ KWA3SliceCore.spatialH,
    0 ≤ KWCoordinateLaplacian.laplacian (fun p => h ![p.1, p.2.1, p.2.2]) (z 0, z 1, z 2)) →
  ∀ z ∈ KWA3SliceCore.spatialH, ∀ r : ℝ, 0 < r → r ≤ z 2 / 2 →
    (volume (qball z r)).toReal * h z ≤ ∫ w in qball z r, h w

theorem original_target_defeq : MeanTarget = OriginalMeanTarget := rfl

theorem arbitrary_original_geometry (z : KWA3StaticSlices.SpatialPoint)
    (hz : z ∈ KWA3SliceCore.spatialH) :
    (volume (qball z (z 2 / 2))).toReal = Real.pi * (z 2)^3 / 6 :=
  qball_volume_half_height z hz

theorem qball_subset_original (z : P) (r : ℝ) (hz : z ∈ KWA3SliceCore.spatialH)
    (hr : 0 < r) (hry : r ≤ z 2 / 2) : qball z r ⊆ KWA3SliceCore.spatialH := by
  intro w hw
  have hwc : w ∈ qclosedBall z r := by
    change (∑ j : Fin 3, (w j - z j)^2) ≤ r^2
    exact le_of_lt hw
  exact (height_closed z w r hz hr hry hwc).2.2

theorem original_restricted_integral (h : P → ℝ) (z : P) (r : ℝ)
    (hz : z ∈ KWA3SliceCore.spatialH) (hr : 0 < r) (hry : r ≤ z 2 / 2) :
    (∫ w in qball z r, h w ∂KWA3SliceMeasure.spatialMeasure) = ∫ w in qball z r, h w := by
  change (∫ w, h w ∂((volume.restrict H).restrict (qball z r))) = _
  have hs : qball z r ⊆ H := qball_subset_original z r hz hr hry
  rw [Measure.restrict_restrict_of_subset hs]

end BallMeanBinding1157

set_option pp.fullNames true
#print BallMeanBinding1157.OriginalMeanTarget
#check @HasFDerivAt.comp_hasDerivAt
#check @HasDerivAt.congr_of_eventuallyEq
#check @ContinuousOn.integrableOn_compact
