import CClosedGraphInterface
import CAngularNullLimitClosed

/-! # Packet 011, helper A: the zero fiber of the completed core graph

If `(0, a)` lies in `closedGraph` (the closure of the original core graph in the maximum-norm
product `ValueL2 × AngularL2`), then `a = 0`.

Route (no abstract supplier): unfold membership in the closure to an explicit sequence of
points of the *original* core graph converging to `(0, a)` (`mem_closure_iff_seq_limit`, valid
because the ambient product of two `Lp` spaces is a metric space, hence Fréchet–Urysohn).  Each
point of that sequence is an actual `CorePair` — some actual `SliceCore` witness sampled at some
positive radius — with witnesses and radii allowed to vary with `n`.  Project the convergence to
the two coordinates and instantiate the accepted 009 capstone
`KWAngularNullLimit.corePair_null_limit` with exactly `hcore`, `hf`, `ha`. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularClosedGraph

open MeasureTheory Measure Set Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWCSliceJets
open KWAngularCarrier KWValueCarrier KWAngularCoreUnique KWAngularCoreLinear KWAngularNullLimit KWRegularityImports
open scoped ContDiff

/-- **Zero fiber of the completed graph.**  A closure point with zero value profile has zero
angular part: it is the limit of actual core pairs `(f n, a n)` with `f n → 0`, `a n → a`, so the
accepted null-limit theorem gives `a = 0`. -/
theorem closedGraph_zero_fiber {a : AngularL2} (h : ((0 : ValueL2), a) ∈ closedGraph) : a = 0 := by
  rw [mem_closedGraph_iff] at h
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 h
  have hcore : ∀ n, CorePair (x n).1 (x n).2 := fun n => hx n
  have hf : Tendsto (fun n => (x n).1) atTop (𝓝 (0 : ValueL2)) := hlim.fst_nhds
  have ha : Tendsto (fun n => (x n).2) atTop (𝓝 a) := hlim.snd_nhds
  exact corePair_null_limit hcore hf ha

/-- The same statement with the value coordinate given by an equation. -/
theorem closedGraph_zero_fiber' {f : ValueL2} {a : AngularL2} (hp : (f, a) ∈ closedGraph)
    (hf : f = 0) : a = 0 := by
  subst hf
  exact closedGraph_zero_fiber hp

end KWAngularClosedGraph

#print axioms KWAngularClosedGraph.closedGraph_zero_fiber
#print axioms KWAngularClosedGraph.closedGraph_zero_fiber'
