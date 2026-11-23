import CAngularCoreLinear

/-! # Packet 011 frozen interface: the completed physical core graph

The single shared definition of this packet.  `closedGraph` is the topological closure, taken in
the product `ValueL2 × AngularL2` with its default maximum norm, of the accepted original core
graph `KWAngularCoreLinear.coreGraph` (literal carrier `{p | CorePair p.1 p.2}`).  `G` is its
subtype, `corePoint` the inclusion of an actual core snapshot.  Everything here is a Mathlib
`Submodule.topologicalClosure` unfolding or a `subset_closure` membership; nothing asserts
injectivity, a zero fiber, closability, density, symmetry, an estimate or existence. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularClosedGraph

open MeasureTheory Measure Set Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWCSliceJets
open KWAngularCarrier KWValueCarrier KWAngularCoreUnique KWAngularCoreLinear KWRegularityImports
open scoped ContDiff

/-- **Frozen closure.**  The topological closure of the accepted original core graph, as an
`ℝ`-submodule of `ValueL2 × AngularL2` (maximum product norm). -/
noncomputable def closedGraph : Submodule ℝ (ValueL2 × AngularL2) :=
  coreGraph.topologicalClosure

/-- **Literal carrier**: the set-closure of the original core graph. -/
theorem closedGraph_carrier :
    (closedGraph : Set (ValueL2 × AngularL2)) = closure (coreGraph : Set (ValueL2 × AngularL2)) :=
  Submodule.topologicalClosure_coe coreGraph

theorem mem_closedGraph_iff (p : ValueL2 × AngularL2) :
    p ∈ closedGraph ↔ p ∈ closure (coreGraph : Set (ValueL2 × AngularL2)) := by
  rw [← SetLike.mem_coe, closedGraph_carrier]

theorem mem_closedGraph_iff_closure_corePair (p : ValueL2 × AngularL2) :
    p ∈ closedGraph ↔ p ∈ closure {q : ValueL2 × AngularL2 | CorePair q.1 q.2} :=
  mem_closedGraph_iff p

theorem isClosed_closedGraph : IsClosed (closedGraph : Set (ValueL2 × AngularL2)) :=
  Submodule.isClosed_topologicalClosure coreGraph

theorem coreGraph_le_closedGraph : coreGraph ≤ closedGraph :=
  Submodule.le_topologicalClosure coreGraph

theorem mem_closedGraph_of_corePair {f : ValueL2} {a : AngularL2} (h : CorePair f a) :
    (f, a) ∈ closedGraph :=
  coreGraph_le_closedGraph h

/-- **The completed graph as a space**: the subtype of the closed submodule, with the inherited
(maximum) product norm.  `NormedAddCommGroup`/`NormedSpace ℝ` are Mathlib's submodule instances. -/
abbrev G : Type := ↥closedGraph

/-- The inclusion of an actual core snapshot into the completed graph. -/
noncomputable def corePoint {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) : G :=
  ⟨(valueRep hv r, angularRep hv r), mem_closedGraph_of_corePair (corePair_of_core hv hr)⟩

theorem corePoint_val {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    (corePoint hv hr : ValueL2 × AngularL2) = (valueRep hv r, angularRep hv r) := rfl

/-- The inherited norm is the maximum product norm, literally. -/
theorem norm_G (x : G) : ‖x‖ = max ‖(x : ValueL2 × AngularL2).1‖ ‖(x : ValueL2 × AngularL2).2‖ :=
  Prod.norm_def _

end KWAngularClosedGraph

#print axioms KWAngularClosedGraph.closedGraph
#print axioms KWAngularClosedGraph.closedGraph_carrier
#print axioms KWAngularClosedGraph.corePoint
