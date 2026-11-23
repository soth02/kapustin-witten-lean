import CoreHardySupport

/-! # Packet 025: the rational Hardy weight (frozen interface)

Slot 9 of `angular-017-026`.  This file only defines the auxiliary weight of the frozen plan and proves its
two purely algebraic identities on the open half-space `0 < q 2`.  It is a read-only current-packet
definition shared by the lanes, not a new accepted supplier.  Totalized real division is used for the global
definition; derivative formulas are claimed only on `0 < q 2` (in `HardyWeightCalculus`).

  S(q) = Σ i, q i ^ 2,        hardyWeight j q = (if j = 2 then 1 / (2 * q 2) else 0) - q j / (2 * S q).
-/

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

/-- `S(q) = Σᵢ qᵢ²`, the squared Euclidean radius of a spatial point (literally `rad q ^ 2`). -/
noncomputable def sumSq (q : SpatialPoint) : ℝ := ∑ i : Fin 3, (q i) ^ 2

/-- The rational Hardy weight `W_j(q) = (if j = 2 then 1/(2 q₂) else 0) - q_j/(2 S(q))`. -/
noncomputable def hardyWeight (j : Fin 3) (q : SpatialPoint) : ℝ :=
  (if j = 2 then 1 / (2 * q 2) else 0) - q j / (2 * sumSq q)

theorem sumSq_apply (q : SpatialPoint) : sumSq q = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
  simp [sumSq, Fin.sum_univ_three]

theorem sumSq_pos_of_height {q : SpatialPoint} (hq : 0 < q 2) : 0 < sumSq q := by
  rw [sumSq_apply]
  have h2 : 0 < q 2 ^ 2 := pow_pos hq 2
  nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]

theorem hardyWeight_zero (q : SpatialPoint) : hardyWeight 0 q = -(q 0 / (2 * sumSq q)) := by
  unfold hardyWeight; rw [if_neg (by decide)]; ring

theorem hardyWeight_one (q : SpatialPoint) : hardyWeight 1 q = -(q 1 / (2 * sumSq q)) := by
  unfold hardyWeight; rw [if_neg (by decide)]; ring

theorem hardyWeight_two (q : SpatialPoint) : hardyWeight 2 q = 1 / (2 * q 2) - q 2 / (2 * sumSq q) := by
  unfold hardyWeight; rw [if_pos rfl]

/-- Tangentiality: `Σ_j q_j W_j(q) = 0` on the open half-space. -/
theorem sum_coord_mul_hardyWeight {q : SpatialPoint} (hq : 0 < q 2) :
    ∑ j : Fin 3, q j * hardyWeight j q = 0 := by
  have hS := sumSq_pos_of_height hq
  rw [Fin.sum_univ_three, hardyWeight_zero, hardyWeight_one, hardyWeight_two, sumSq_apply] at *
  have hS' : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 ≠ 0 := hS.ne'
  have hc : q 2 ≠ 0 := hq.ne'
  field_simp
  ring

/-- `Σ_j W_j(q)² = 1/(4 q₂²) - 1/(4 S(q))` on the open half-space. -/
theorem sum_hardyWeight_sq {q : SpatialPoint} (hq : 0 < q 2) :
    ∑ j : Fin 3, hardyWeight j q ^ 2 = 1 / (4 * q 2 ^ 2) - 1 / (4 * sumSq q) := by
  have hS := sumSq_pos_of_height hq
  rw [Fin.sum_univ_three, hardyWeight_zero, hardyWeight_one, hardyWeight_two, sumSq_apply] at *
  have hS' : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 ≠ 0 := hS.ne'
  have hc : q 2 ≠ 0 := hq.ne'
  field_simp
  ring

end KWReverseCore

#print axioms KWReverseCore.sum_coord_mul_hardyWeight
#print axioms KWReverseCore.sum_hardyWeight_sq
