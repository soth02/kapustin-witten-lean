import CoreHardyWeightedSplit

/-! # Packet 026 (parent): the everywhere pointwise radial cancellation

The accepted review-025 weighted identity produces a *shell* derivative energy
`∑_j (spatialCoordDeriv (coreShell v R s) q j)^2`, whose `j`-th entry carries an artificial radial
term `deriv η₀ ρ · u_j · valueOutput` on top of the genuine tangential term
`η₀ ρ / ρ · angularOutput (Sum.inl (s,j))`.  This module shows that the artificial term is invisible
to the Hardy weight: the difference between the shell derivative `D_j` and the derivative lift
`G_j = liftD η₀ (derivPart · j s)` is a fixed scalar times the *direction* coordinate `u_j`, and
`∑_j q_j · hardyWeight j q = 0` (review-025 `sum_coord_mul_hardyWeight`).

Consequently `∑_j D_j^2 − ∑_j (D_j − H_j)^2 = ∑_j G_j^2 − ∑_j (G_j − H_j)^2` **everywhere**, with
`H_j = coreShell v R s q · hardyWeight j q`.  Off the upper half-space both `coreShell` and `liftD`
vanish, so both sides are `0` without any statement about `D_j` there — this is why the identity is
stated pointwise on all of `SpatialPoint` rather than almost everywhere.

Nothing here assumes the cancellation; it is proved from the accepted review-008 derivative formula
and the accepted review-025 weight tangency.  The review-only `LookAheadCancellation` probe of
review-025 is neither imported nor cited as evidence. -/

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

/-- The derivative lift of the tangential slot block, written out on the upper half-space. -/
theorem tangentialLift_apply_of_height {R : ℝ} (s : Slot) (j : Fin 3) {q : SpatialPoint}
    (hq : 0 < q 2) :
    liftD η₀ (fun u : sphere (0 : E3) 1 => derivPart (angularOutput v R u) j s) q
      = η₀ (rad q) / rad q * angularOutput v R (dirOf q hq) (Sum.inl (s, j)) := by
  have hmem : q ∈ spatialH := hq
  rw [liftD_apply, dif_pos hmem]
  simp only [derivPart_apply]

/-- Off the upper half-space the derivative lift vanishes. -/
theorem tangentialLift_apply_of_not_height {R : ℝ} (s : Slot) (j : Fin 3) {q : SpatialPoint}
    (hq : ¬ 0 < q 2) :
    liftD η₀ (fun u : sphere (0 : E3) 1 => derivPart (angularOutput v R u) j s) q = 0 := by
  have hmem : q ∉ spatialH := hq
  rw [liftD_apply, dif_neg hmem]

/-- Off the upper half-space the core shell vanishes. -/
theorem coreShell_eq_zero_of_not_height {R : ℝ} (s : Slot) {q : SpatialPoint} (hq : ¬ 0 < q 2) :
    coreShell v R s q = 0 := by
  have hmem : q ∉ spatialH := hq
  rw [coreShell_def, liftV_apply, dif_neg hmem]

/-- **The Hardy weight does not see the radial term.**  Pairing the shell derivative with the Hardy
weight gives the same number as pairing the pure derivative lift with it. -/
theorem sum_mul_hardyWeight_tangential (hv : SliceCore v) {R : ℝ} (s : Slot) {q : SpatialPoint}
    (hq : 0 < q 2) :
    ∑ j : Fin 3, spatialCoordDeriv (coreShell v R s) q j * hardyWeight j q
      = ∑ j : Fin 3,
          liftD η₀ (fun u : sphere (0 : E3) 1 => derivPart (angularOutput v R u) j s) q
            * hardyWeight j q := by
  have hD : ∀ j : Fin 3, spatialCoordDeriv (coreShell v R s) q j
      = deriv η₀ (rad q) * (dirOf q hq : E3) j * valueOutput v R (dirOf q hq) s
        + η₀ (rad q) / rad q * angularOutput v R (dirOf q hq) (Sum.inl (s, j)) :=
    fun j => spatialCoordDeriv_coreShell hv s q hq j
  have hG : ∀ j : Fin 3,
      liftD η₀ (fun u : sphere (0 : E3) 1 => derivPart (angularOutput v R u) j s) q
        = η₀ (rad q) / rad q * angularOutput v R (dirOf q hq) (Sum.inl (s, j)) :=
    fun j => tangentialLift_apply_of_height s j hq
  have hu : ∀ j : Fin 3, (dirOf q hq : E3) j = (rad q)⁻¹ * q j := fun j => dirOf_apply q hq j
  have hsum := sum_coord_mul_hardyWeight hq
  simp only [Fin.sum_univ_three] at hsum ⊢
  rw [hD 0, hD 1, hD 2, hG 0, hG 1, hG 2, hu 0, hu 1, hu 2]
  linear_combination
    (deriv η₀ (rad q) * valueOutput v R (dirOf q hq) s * (rad q)⁻¹) * hsum

/-- **The everywhere pointwise cancellation** of the plan: subtracting the weighted square removes the
artificial radial contribution, leaving exactly the tangential derivative lift. -/
theorem tangential_cancellation (hv : SliceCore v) {R : ℝ} (s : Slot) (q : SpatialPoint) :
    (∑ j : Fin 3, spatialCoordDeriv (coreShell v R s) q j ^ 2)
        - ∑ j : Fin 3,
            (spatialCoordDeriv (coreShell v R s) q j - coreShell v R s q * hardyWeight j q) ^ 2
      = (∑ j : Fin 3,
            liftD η₀ (fun u : sphere (0 : E3) 1 => derivPart (angularOutput v R u) j s) q ^ 2)
        - ∑ j : Fin 3,
            (liftD η₀ (fun u : sphere (0 : E3) 1 => derivPart (angularOutput v R u) j s) q
              - coreShell v R s q * hardyWeight j q) ^ 2 := by
  by_cases hq : 0 < q 2
  · have key := sum_mul_hardyWeight_tangential (v := v) (R := R) hv s hq
    simp only [Fin.sum_univ_three] at key ⊢
    linear_combination (2 * coreShell v R s q) * key
  · have hF : coreShell v R s q = 0 := coreShell_eq_zero_of_not_height s hq
    have hG : ∀ j : Fin 3,
        liftD η₀ (fun u : sphere (0 : E3) 1 => derivPart (angularOutput v R u) j s) q = 0 :=
      fun j => tangentialLift_apply_of_not_height s j hq
    simp only [Fin.sum_univ_three, hF, hG 0, hG 1, hG 2]
    ring

end KWReverseCore

#print axioms KWReverseCore.tangentialLift_apply_of_height
#print axioms KWReverseCore.tangentialLift_apply_of_not_height
#print axioms KWReverseCore.coreShell_eq_zero_of_not_height
#print axioms KWReverseCore.sum_mul_hardyWeight_tangential
#print axioms KWReverseCore.tangential_cancellation
