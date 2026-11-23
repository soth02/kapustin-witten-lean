import ClosedGraphZeroFiber

/-! # Packet 011: the faithful completed physical core graph

`closedGraph` (frozen interface) is the topological closure, in `ValueL2 × AngularL2` with its
maximum product norm, of the accepted original core graph `coreGraph` (literal carrier
`{p | CorePair p.1 p.2}`).  `G` is its subtype.  This module supplies

* `CompleteSpace G` (a closed subspace of the complete product);
* the restricted continuous linear projections `J : G →L[ℝ] ValueL2`, `A : G →L[ℝ] AngularL2`
  with `J x = x.val.1`, `A x = x.val.2`;
* **injectivity of `J` on the completed graph**, from helper A's zero-fiber theorem
  `closedGraph_zero_fiber` (itself an instance of the accepted 009 null limit
  `corePair_null_limit` applied to an explicit sequence of actual core pairs) together with the
  accepted 010 submodule structure (the difference of two graph points is a graph point);
* the core inclusion `corePoint` with its `J`/`A` equations, and **density of the actual core
  points in `G`** (`closure_core_eq_univ`, `dense_core`).

Density is inside the completed graph only; nothing here says `J '' G` is dense in `ValueL2`,
and no operator `B`, symmetry, form/graph bound, inverse, joint radial admission or existence
statement is made. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularClosedGraph

open MeasureTheory Measure Set Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWCSliceJets
open KWAngularCarrier KWValueCarrier KWAngularCoreUnique KWAngularCoreLinear KWAngularNullLimit
open KWRegularityImports
open scoped ContDiff

/-! ## 1. `G` is complete -/

/-- A closed submodule of the complete product is complete. -/
instance instCompleteSpaceG : CompleteSpace G := isClosed_closedGraph.completeSpace_coe

/-! ## 2. The restricted projections -/

/-- **Value projection**: the first continuous linear projection restricted to `G`. -/
noncomputable def J : G →L[ℝ] ValueL2 :=
  (ContinuousLinearMap.fst ℝ ValueL2 AngularL2).comp closedGraph.subtypeL

/-- **Angular projection**: the second continuous linear projection restricted to `G`. -/
noncomputable def A : G →L[ℝ] AngularL2 :=
  (ContinuousLinearMap.snd ℝ ValueL2 AngularL2).comp closedGraph.subtypeL

theorem J_apply (x : G) : J x = (x : ValueL2 × AngularL2).1 := rfl

theorem A_apply (x : G) : A x = (x : ValueL2 × AngularL2).2 := rfl

theorem J_corePoint {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    J (corePoint hv hr) = valueRep hv r := rfl

theorem A_corePoint {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    A (corePoint hv hr) = angularRep hv r := rfl

theorem corePair_corePoint {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    CorePair (J (corePoint hv hr)) (A (corePoint hv hr)) := corePair_of_core hv hr

/-! ## 3. `J` is injective on the completed graph -/

/-- **Injectivity of the value projection on the closure.**  For `x, y : G` with `J x = J y`,
`x - y` lies in the closed submodule and has first coordinate `0`; the zero-fiber theorem forces
its second coordinate to vanish. -/
theorem J_injective : Function.Injective J := by
  intro x y hxy
  have hsub : ((x - y : G) : ValueL2 × AngularL2) ∈ closedGraph := (x - y).2
  have hxy' : (x : ValueL2 × AngularL2).1 = (y : ValueL2 × AngularL2).1 := by
    rw [← J_apply, ← J_apply]; exact hxy
  have h1 : ((x - y : G) : ValueL2 × AngularL2).1 = 0 := by
    rw [Submodule.coe_sub, Prod.fst_sub]; exact sub_eq_zero.2 hxy'
  have h2 : ((x - y : G) : ValueL2 × AngularL2).2 = 0 := closedGraph_zero_fiber' hsub h1
  have hz : ((x - y : G) : ValueL2 × AngularL2) = 0 := Prod.ext h1 h2
  exact sub_eq_zero.1 ((Submodule.coe_eq_zero).1 hz)

theorem eq_of_J_eq {x y : G} (h : J x = J y) : x = y := J_injective h

/-- **Single-valuedness on the closure**: equal value projections force equal angular
projections. -/
theorem A_eq_of_J_eq {x y : G} (h : J x = J y) : A x = A y := by rw [J_injective h]

/-- Kernel form: `J x = 0` on `G` forces `x = 0`. -/
theorem eq_zero_of_J_eq_zero {x : G} (h : J x = 0) : x = 0 :=
  J_injective (by rw [h, map_zero])

/-! ## 4. The actual core points are dense in `G` -/

/-- The image in the product of the core points of `G` contains the original core graph. -/
theorem coreGraph_subset_image_core :
    (coreGraph : Set (ValueL2 × AngularL2)) ⊆
      ((↑) : G → ValueL2 × AngularL2) '' {y : G | CorePair (J y) (A y)} := by
  intro p hp
  exact ⟨⟨p, coreGraph_le_closedGraph hp⟩, hp, rfl⟩

/-- Every point of the completed graph is a limit of actual core points, inside `G`. -/
theorem mem_closure_core (x : G) : x ∈ closure {y : G | CorePair (J y) (A y)} := by
  rw [closure_subtype]
  exact closure_mono coreGraph_subset_image_core ((mem_closedGraph_iff _).1 x.2)

/-- **Density of the actual core points in the completed graph.**  Density inside `G` only;
not density of `J '' G` in `ValueL2`. -/
theorem closure_core_eq_univ : closure {y : G | CorePair (J y) (A y)} = Set.univ :=
  Set.eq_univ_iff_forall.2 mem_closure_core

theorem dense_core : Dense {y : G | CorePair (J y) (A y)} := mem_closure_core

end KWAngularClosedGraph

#print axioms KWAngularClosedGraph.instCompleteSpaceG
#print axioms KWAngularClosedGraph.J
#print axioms KWAngularClosedGraph.A
#print axioms KWAngularClosedGraph.J_apply
#print axioms KWAngularClosedGraph.A_apply
#print axioms KWAngularClosedGraph.J_injective
#print axioms KWAngularClosedGraph.closure_core_eq_univ
#print axioms KWAngularClosedGraph.dense_core
