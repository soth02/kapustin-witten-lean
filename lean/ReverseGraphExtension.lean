import ReverseCoreInterface

/-! # Packet 023, Helper B: extension of the core reverse bound to the completed graph

Conditional **only** on the frozen open predicate `CoreReverseBound CZ` (the literal reverse graph inequality at every
actual `corePoint hv hr` with one fixed `CZ`), this module extends the inequality to every element of the accepted
completed graph `G` (maximum product norm), using density of the actual core points inside `G`
(`KWAngularClosedGraph.closure_core_eq_univ`) and continuity of the accepted continuous linear maps `A`, `B`, `J`.
It does not discharge `CoreReverseBound`; the hypothesis stays visible.  No ValueL2 image-density, self-adjointness or
spectral construction is used. -/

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

/-- Density inside `G` of the literal core carrier, in the form used below. -/
private theorem forall_of_closed_of_core {S : Set G} (hS : IsClosed S)
    (hcore : {y : G | CorePair (J y) (A y)} ⊆ S) : ∀ x : G, x ∈ S := by
  intro x
  have h := closure_minimal hcore hS
  rw [closure_core_eq_univ] at h
  exact h (Set.mem_univ x)

/-- **Extension of the core reverse bound to the completed graph**, conditional only on `CoreReverseBound CZ`.
The fixed constant `CZ` precedes every field/radius quantifier. -/
theorem angularGraphBound_of_core {CZ : ℝ} (hcore : CoreReverseBound CZ) : AngularGraphBound A J B CZ := by
  intro g
  have hclosed : IsClosed {x : G | ‖A x‖ ^ 2 ≤ CZ * (‖B x‖ ^ 2 + ‖J x‖ ^ 2)} :=
    isClosed_le ((continuous_norm.comp A.continuous).pow 2)
      (continuous_const.mul (((continuous_norm.comp B.continuous).pow 2).add
        ((continuous_norm.comp J.continuous).pow 2)))
  have hsub : {y : G | CorePair (J y) (A y)} ⊆ {x : G | ‖A x‖ ^ 2 ≤ CZ * (‖B x‖ ^ 2 + ‖J x‖ ^ 2)} := by
    intro y hy
    obtain ⟨v, hv, r, hr, rfl⟩ := corePoint_of_corePair hy
    exact hcore hv hr
  exact forall_of_closed_of_core hclosed hsub g

end KWReverseCore

#print axioms KWReverseCore.angularGraphBound_of_core
