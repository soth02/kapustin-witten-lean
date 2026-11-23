import SymmetryInterface

/-! # Packet 021, Helper B: extension of core symmetry to the completed graph

Conditional **only** on the frozen `CoreSymmetric` (the literal core identity at actual `corePoint`s), this
module extends the pairing identity in both arguments to every element of the accepted completed graph
`G` (maximum product norm), using density of the actual core points inside `G`
(`KWAngularClosedGraph.closure_core_eq_univ`) and continuity of the accepted continuous linear maps `J`, `B`.
No ValueL2 image-density, completeness or spectral construction is used.  The hypothesis stays visible. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWAngularCoreSymmetry

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWAngularCoreUnique KWCRadialInterface
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- Density inside `G` of the literal core carrier, in the form used below. -/
private theorem forall_of_closed_of_core {S : Set G} (hS : IsClosed S)
    (hcore : {y : G | CorePair (J y) (A y)} ⊆ S) : ∀ x : G, x ∈ S := by
  intro x
  have h := closure_minimal hcore hS
  rw [closure_core_eq_univ] at h
  exact h (Set.mem_univ x)

/-- Step 1: for a fixed actual core point `y`, extend in the first argument over all of `G`. -/
private theorem symm_core_right (hcore : CoreSymmetric) (x : G) {w : SliceCorrection}
    (hw : SliceCore w) {s : ℝ} (hs : 0 < s) :
    ⟪J x, B (corePoint hw hs)⟫_ℝ = ⟪B x, J (corePoint hw hs)⟫_ℝ := by
  have hclosed : IsClosed {x : G | ⟪J x, B (corePoint hw hs)⟫_ℝ = ⟪B x, J (corePoint hw hs)⟫_ℝ} :=
    isClosed_eq (J.continuous.inner continuous_const) (B.continuous.inner continuous_const)
  have hsub : {y : G | CorePair (J y) (A y)} ⊆
      {x : G | ⟪J x, B (corePoint hw hs)⟫_ℝ = ⟪B x, J (corePoint hw hs)⟫_ℝ} := by
    intro y hy
    obtain ⟨v, hv, r, hr, rfl⟩ := corePoint_of_corePair hy
    exact hcore hv hw hr hs
  exact forall_of_closed_of_core hclosed hsub x

/-- **Extension of core symmetry to the completed graph**, conditional only on `CoreSymmetric`. -/
theorem symmetricPair_of_core (hcore : CoreSymmetric) : KWCRadialInterface.SymmetricPair J B := by
  intro x y
  have hclosed : IsClosed {y : G | ⟪J x, B y⟫_ℝ = ⟪B x, J y⟫_ℝ} :=
    isClosed_eq (continuous_const.inner B.continuous) (continuous_const.inner J.continuous)
  have hsub : {y : G | CorePair (J y) (A y)} ⊆ {y : G | ⟪J x, B y⟫_ℝ = ⟪B x, J y⟫_ℝ} := by
    intro y hy
    obtain ⟨w, hw, s, hs, rfl⟩ := corePoint_of_corePair hy
    exact symm_core_right hcore x hw hs
  exact forall_of_closed_of_core hclosed hsub y

end KWAngularCoreSymmetry

#print axioms KWAngularCoreSymmetry.symmetricPair_of_core
