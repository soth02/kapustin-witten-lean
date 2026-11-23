import CoreHardyWeightedIdentity
import HardyWeightedTransport

/-! # Packet 025: the split weighted identity and its `cD η₀` transport

Each weighted block is nonnegative and dominated by the integrable combined block, hence integrable; the combined
identity splits into the plan's displayed form, and the two blocks transport to the hemisphere with the common
radial constant `cD η₀` (helper-B module).  No Hardy bound is claimed: the gradient block on the left is the
Cartesian shell gradient, not yet the slot energy `Egrad`. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWReverseCore

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWAngularCoreUnique KWCRadialInterface KWCRadialQuadratic KWCRadialEstimate
open KWAngularCoreSymmetry KWAngularCoreEnergy
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

variable {v : SliceCorrection}

theorem sumSq_nonneg (q : SpatialPoint) : 0 ≤ sumSq q :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (q i))

theorem integrable_coreShell_sq_div_height (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) :
    Integrable (fun q : SpatialPoint => coreShell v R s q ^ 2 / q 2 ^ 2) (volume : Measure SpatialPoint) := by
  have hG := (integrable_combined_block hv hR s).const_mul 4
  have hmeas : AEStronglyMeasurable (fun q : SpatialPoint => coreShell v R s q ^ 2 / q 2 ^ 2) volume :=
    (((coreShell_contDiff hv hR s).continuous.measurable.pow_const 2).div
      ((measurable_pi_apply 2).pow_const 2)).aestronglyMeasurable
  refine hG.mono' hmeas (Filter.Eventually.of_forall (fun q => ?_))
  have h1 : 0 ≤ coreShell v R s q ^ 2 / q 2 ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2 : 0 ≤ coreShell v R s q ^ 2 / sumSq q := div_nonneg (sq_nonneg _) (sumSq_nonneg q)
  rw [Real.norm_eq_abs, abs_of_nonneg h1]
  linarith

theorem integrable_coreShell_sq_div_sumSq (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) :
    Integrable (fun q : SpatialPoint => coreShell v R s q ^ 2 / sumSq q) (volume : Measure SpatialPoint) := by
  have hG := (integrable_combined_block hv hR s).const_mul (4 / 3)
  have hS : Measurable sumSq := Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).pow_const 2)
  have hmeas : AEStronglyMeasurable (fun q : SpatialPoint => coreShell v R s q ^ 2 / sumSq q) volume :=
    (((coreShell_contDiff hv hR s).continuous.measurable.pow_const 2).div hS).aestronglyMeasurable
  refine hG.mono' hmeas (Filter.Eventually.of_forall (fun q => ?_))
  have h1 : 0 ≤ coreShell v R s q ^ 2 / q 2 ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2 : 0 ≤ coreShell v R s q ^ 2 / sumSq q := div_nonneg (sq_nonneg _) (sumSq_nonneg q)
  rw [Real.norm_eq_abs, abs_of_nonneg h2]
  linarith

/-- **The weighted square identity**, exactly in the plan's displayed form. -/
theorem coreShell_weighted_identity (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) :
    ∫ q, ∑ j : Fin 3, spatialCoordDeriv (coreShell v R s) q j ^ 2 ∂(volume : Measure SpatialPoint)
      = ∫ q, ∑ j : Fin 3, (spatialCoordDeriv (coreShell v R s) q j - coreShell v R s q * hardyWeight j q) ^ 2
          ∂(volume : Measure SpatialPoint)
        + (1 / 4) * ∫ q, coreShell v R s q ^ 2 / q 2 ^ 2 ∂(volume : Measure SpatialPoint)
        + (3 / 4) * ∫ q, coreShell v R s q ^ 2 / sumSq q ∂(volume : Measure SpatialPoint) := by
  rw [coreShell_weighted_identity_combined hv hR s,
    integral_add ((integrable_coreShell_sq_div_height hv hR s).const_mul (1 / 4))
      ((integrable_coreShell_sq_div_sumSq hv hR s).const_mul (3 / 4)),
    integral_mul_left, integral_mul_left, add_assoc]

/-- The same identity with both weighted blocks transported to the hemisphere with the common constant
`cD η₀` (helper-B transport, review-007 `cD`). -/
theorem coreShell_weighted_identity_transported (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) :
    ∫ q, ∑ j : Fin 3, spatialCoordDeriv (coreShell v R s) q j ^ 2 ∂(volume : Measure SpatialPoint)
      = ∫ q, ∑ j : Fin 3, (spatialCoordDeriv (coreShell v R s) q j - coreShell v R s q * hardyWeight j q) ^ 2
          ∂(volume : Measure SpatialPoint)
        + KWAngularShellLift.cD η₀ * ((1 / 4) * ∫ u : sphere (0 : E3) 1, (coreProfile v R s u / (u : E3) 2) ^ 2 ∂σplus
            + (3 / 4) * ∫ u : sphere (0 : E3) 1, (coreProfile v R s u) ^ 2 ∂σplus) := by
  rw [coreShell_weighted_identity hv hR s, coreShell_height_sq_integral hv hR s]
  have h := coreShell_radius_sq_integral hv hR s
  unfold sumSq
  rw [h]
  ring

end KWReverseCore

#print axioms KWReverseCore.coreShell_weighted_identity
#print axioms KWReverseCore.coreShell_weighted_identity_transported
