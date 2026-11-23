import AnalyticShapes713

set_option autoImplicit false
noncomputable section

namespace KerRealStep5RowA6S2Weight776
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWTargetApproximation
open KWSequential713 MeasureTheory Set
open scoped ContDiff ENNReal Topology

/-- The elementary scalar conversion; positivity is used only to undo `log`. -/
theorem exp_bounds_of_log_bound (u r M : ℝ) (hr : 0 < r)
    (h : |u - Real.log r| ≤ M) :
    Real.exp (-M) * r ≤ Real.exp u ∧ Real.exp u ≤ Real.exp M * r := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor
  · calc
      Real.exp (-M) * r = Real.exp (-M + Real.log r) := by
        rw [Real.exp_add, Real.exp_log hr]
      _ ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
  · calc
      Real.exp u ≤ Real.exp (M + Real.log r) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp M * r := by rw [Real.exp_add, Real.exp_log hr]

/-- Both strand radii are positive even above a strand or at coincident centers. -/
theorem strandRadius_pos (a : ℝ) (z : SpatialPoint) (hz : z ∈ spatialH) :
    0 < strandRadius a z := by
  change 0 < z 2 at hz
  apply Real.sqrt_pos.mpr
  nlinarith [sq_nonneg (z 0 - a), sq_nonneg (z 1), sq_pos_of_pos hz]

/-- Literal time insertion, center signs and the two radius factors agree. -/
theorem slice_distanceProduct (d : Data) (z : SpatialPoint) :
    distanceProduct d (insertTime 0 z) = strandRadius d.a z * strandRadius (-d.a) z := by
  change Real.sqrt ((z 0 - KWTargetApproximation.center d 0)^2 + (z 1)^2 + (z 2)^2) *
    Real.sqrt ((z 0 - KWTargetApproximation.center d 1)^2 + (z 1)^2 + (z 2)^2) = _
  simp [KWTargetApproximation.center, strandRadius]

/-- Only continuity on the measured open half-space is needed here. -/
theorem exp_slice_aestronglyMeasurable (d : Data) (hs : KWMinimumTarget.ScalarSmooth d) :
    AEStronglyMeasurable (fun z => Real.exp (U d (insertTime 0 z))) spatialMeasure := by
  have hmap : Continuous (fun z : SpatialPoint => (z 0, z 1, z 2)) :=
    (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
  have hc : ContinuousOn (fun z : SpatialPoint => d.scalar (z 0, z 1, z 2)) spatialH :=
    hs.continuousOn.comp hmap.continuousOn (fun _ hz => hz)
  have he : ContinuousOn (fun z => Real.exp (U d (insertTime 0 z))) spatialH := by
    simpa only [U, KWScalarCoordinateBridge.liftSpatial,
      KWScalarCoordinateBridge.spatialPoint, insertTime_succ] using
      Real.continuous_exp.comp_continuousOn hc
  exact he.aestronglyMeasurable (isOpen_lt continuous_const (continuous_apply 2)).measurableSet

end KerRealStep5RowA6S2Weight776
