import HardyWeightCalculus
import HardyWeightRegularity

/-! # Packet 025: the weighted shell integration by parts with the singular Hardy weight

`F = coreShell v R s`, `W_j = hardyWeight j`.  The product `F·W_j` is globally smooth and compactly supported
(`HardyWeightRegularity`, the field's own vanishing collar absorbs the singularity of `W`), so the accepted
review-009 `coreShell_integration_by_parts` applies with `ψ = F·W_j`.  The product rule is proved on the open
half-space and the totalized form `F·∂_j(F W_j) = F·(∂_jF·W_j + F·∂_jW_j)` holds everywhere because `F = 0` off
the half-space.  All integrals are on the full `volume : Measure SpatialPoint`. -/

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

/-- A smooth field's coordinate slice has the actual `spatialCoordDeriv` as derivative. -/
theorem hasDerivAt_slice_of_contDiff {F : SpatialPoint → ℝ} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (q : SpatialPoint) (j : Fin 3) :
    HasDerivAt (fun t => F (Function.update q j t)) (spatialCoordDeriv F q j) (q j) := by
  have h1 : DifferentiableAt ℝ F (Function.update q j (q j)) := hF.differentiable (by simp) _
  have h2 : DifferentiableAt ℝ (Function.update q j) (q j) := (_root_.hasDerivAt_update q j (q j)).differentiableAt
  exact (h1.comp (q j) h2).hasDerivAt

/-- **Product rule on the half-space**: `∂_j(F W_j) = ∂_jF · W_j + F · ∂_jW_j` for `0 < q 2`. -/
theorem spatialCoordDeriv_coreShell_mul_hardyWeight (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot)
    (j : Fin 3) {q : SpatialPoint} (hq : 0 < q 2) :
    spatialCoordDeriv (fun w => coreShell v R s w * hardyWeight j w) q j
      = spatialCoordDeriv (coreShell v R s) q j * hardyWeight j q
        + coreShell v R s q * spatialCoordDeriv (hardyWeight j) q j := by
  have hF := hasDerivAt_slice_of_contDiff (coreShell_contDiff hv hR s) q j
  have hW := hasDerivAt_hardyWeight_slice q hq j
  have h := (hF.mul hW).deriv
  rw [Function.update_eq_self] at h
  exact h

/-- **Totalized product rule**: multiplied by `F`, the product rule holds at every point, because `F = 0`
wherever `¬ 0 < q 2`. -/
theorem coreShell_mul_spatialCoordDeriv_mul_hardyWeight (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot)
    (j : Fin 3) (q : SpatialPoint) :
    coreShell v R s q * spatialCoordDeriv (fun w => coreShell v R s w * hardyWeight j w) q j
      = coreShell v R s q * (spatialCoordDeriv (coreShell v R s) q j * hardyWeight j q
          + coreShell v R s q * spatialCoordDeriv (hardyWeight j) q j) := by
  by_cases hq : 0 < q 2
  · rw [spatialCoordDeriv_coreShell_mul_hardyWeight hv hR s j hq]
  · rw [coreShell_eq_zero_of_not_pos hq]; ring

/-- **Weighted integration by parts** with the singular weight, on the full volume:
`∫ ∂_jF · (F W_j) = -∫ F · ∂_j(F W_j)`. -/
theorem coreShell_weighted_ibp (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) (j : Fin 3) :
    ∫ q, spatialCoordDeriv (coreShell v R s) q j * (coreShell v R s q * hardyWeight j q)
        ∂(volume : Measure SpatialPoint)
      = - ∫ q, coreShell v R s q * spatialCoordDeriv (fun w => coreShell v R s w * hardyWeight j w) q j
        ∂(volume : Measure SpatialPoint) :=
  coreShell_integration_by_parts hv hR s j (coreShell_mul_hardyWeight_contDiff hv hR s j)
    (coreShell_mul_hardyWeight_hasCompactSupport R s j)

/-- The same identity with the right side expanded by the totalized product rule (integrand congruence,
no integrability claimed for the separate blocks). -/
theorem coreShell_weighted_ibp_expanded (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) (j : Fin 3) :
    ∫ q, spatialCoordDeriv (coreShell v R s) q j * (coreShell v R s q * hardyWeight j q)
        ∂(volume : Measure SpatialPoint)
      = - ∫ q, coreShell v R s q * (spatialCoordDeriv (coreShell v R s) q j * hardyWeight j q
          + coreShell v R s q * spatialCoordDeriv (hardyWeight j) q j) ∂(volume : Measure SpatialPoint) := by
  rw [coreShell_weighted_ibp hv hR s j]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall
    (fun q => coreShell_mul_spatialCoordDeriv_mul_hardyWeight hv hR s j q))

end KWReverseCore

#print axioms KWReverseCore.spatialCoordDeriv_coreShell_mul_hardyWeight
#print axioms KWReverseCore.coreShell_weighted_ibp
#print axioms KWReverseCore.coreShell_weighted_ibp_expanded
