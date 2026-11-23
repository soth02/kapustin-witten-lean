/-
Packet 043, part 1 (frozen interface): the **literal positivity target**, the **signed actual-core
form**, and the **core → completed-graph transfer bridge**.

Nothing here proves positivity.  It fixes, against the owning sources:

* `core_form043` (milestone 2): on an actual core point the angular energy
  `Q g = ‖B g‖² + ⟪J g, B g⟫` equals the `σplus` integral of
  `‖S + R042‖² + ⟪Γ(u)(S + R042), x⟫`, with `x = valueOutput v r u`.  This is the accepted
  review-022 `core_quadratic_fiber` (which already used the Γ-isometry and kept the `-x` offset)
  rewritten through the accepted review-042 `inner_block_actual`.  The sign and the offset are
  *retained*: the integrand is **not** a norm, and `‖W‖² + ⟪x,Γ W⟫ ≥ ‖W‖² - ‖x‖‖W‖` is exactly the
  crude bound that fails when `‖W‖ < ‖x‖`.
* `angularFormNonneg_of_coreEnergyNonneg` (milestone 5, *conditional*): core positivity at every
  actual `corePoint` implies the consumer predicate `AngularFormNonneg J B` on the whole completed
  graph, by continuity of `Q` and the accepted review-011 density `closure_core_eq_univ`.  This is
  a transfer bridge; it assumes the core sign and proves nothing about it.
* `physical_estimate_of_coreEnergyNonneg` (milestone 6, *conditional*): with the accepted
  review-042 derivative bound `derivativeBound042`, core positivity is the **only** remaining input
  of the named physical estimate.

`CoreEnergyNonneg` is the accepted review-022 target predicate, never a supplier here.
-/
import GraphBound042

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWPositivity043

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. Milestone 2: the signed actual-core form -/

/-- **Target 1 (milestone 2).**  The actual-core angular energy, with the `-x` offset already
consumed and the Γ-isometry already used, is the `σplus` integral of
`‖S + R042‖² + ⟪Γ(u)(S + R042), x⟫`.  Every later lane uses exactly this expression. -/
theorem core_form043 {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    KWAngularCoreEnergy.Q (corePoint hv hr)
      = ∫ u : sphere (0 : E3) 1,
          (‖S v r u + KWFull042.R042 ((u : E3)) (valueOutput v r u)‖ ^ 2
            + ⟪gammaFiber ((u : E3))
                (S v r u + KWFull042.R042 ((u : E3)) (valueOutput v r u)),
              valueOutput v r u⟫_ℝ) ∂σplus := by
  rw [KWAngularCoreEnergy.core_quadratic_fiber hv hr]
  simp only [KWFull042.inner_block_actual]

/-! ## 2. Milestone 5: the conditional core → graph transfer -/

/-- `Q` is continuous on the completed graph: `J` and `B` are continuous linear maps. -/
theorem continuous_Q : Continuous (fun g : G => KWAngularCoreEnergy.Q g) := by
  unfold KWAngularCoreEnergy.Q
  exact (B.continuous.norm.pow 2).add (J.continuous.inner B.continuous)

/-- **Transfer bridge (conditional).**  If the angular energy is nonnegative at every *actual*
core point, it is nonnegative on the whole completed graph, hence the literal consumer premise
`AngularFormNonneg J B` holds.  The core hypothesis is **not** proved here. -/
theorem angularFormNonneg_of_coreEnergyNonneg
    (hcore : KWAngularCoreEnergy.CoreEnergyNonneg) :
    KWCRadialQuadratic.AngularFormNonneg KWAngularClosedGraph.J KWAngularOperator.B := by
  rw [KWAngularCoreEnergy.angularFormNonneg_iff]
  intro g
  have hclosed : IsClosed {x : G | 0 ≤ KWAngularCoreEnergy.Q x} :=
    isClosed_le continuous_const continuous_Q
  have hsub : {y : G | KWAngularCoreUnique.CorePair (J y) (KWAngularClosedGraph.A y)} ⊆
      {x : G | 0 ≤ KWAngularCoreEnergy.Q x} := by
    intro y hy
    obtain ⟨w, hw, s, hs, rfl⟩ := KWAngularCoreSymmetry.corePoint_of_corePair hy
    exact hcore hw hs
  have h := closure_minimal hsub hclosed
  rw [closure_core_eq_univ] at h
  exact h (Set.mem_univ g)

/-! ## 3. Milestone 6: the conditional physical consequence -/

/-- **Conditional physical estimate.**  With the accepted review-042 derivative bound, the actual
core sign is the single remaining input of
`KWReverseCore.physical_estimate_of_form_and_derivative_lower_bound`. -/
theorem physical_estimate_of_coreEnergyNonneg
    (hcore : KWAngularCoreEnergy.CoreEnergyNonneg) :
    ∃ CZ : ℝ, 0 ≤ CZ ∧ ∀ w : SliceCorrection, SliceCore w →
      (∫ z, KWA3SliceEnergy.spatialDensity w z ∂spatialMeasure)
        ≤ (1 + 8 * CZ) * ∫ z, ‖origOutput w z‖ ^ 2 ∂spatialMeasure :=
  KWReverseCore.physical_estimate_of_form_and_derivative_lower_bound
    (angularFormNonneg_of_coreEnergyNonneg hcore)
    (c := (1/8 : ℝ)) (C0 := (8/3 : ℝ)) (C1 := (9/2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) KWFull042.derivativeBound042

end KWPositivity043

#print axioms KWPositivity043.core_form043
#print axioms KWPositivity043.continuous_Q
#print axioms KWPositivity043.angularFormNonneg_of_coreEnergyNonneg
#print axioms KWPositivity043.physical_estimate_of_coreEnergyNonneg
