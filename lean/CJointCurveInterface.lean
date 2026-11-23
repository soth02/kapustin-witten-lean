import CAngularClosedGraph

/-! # Packet 012 frozen interface: one radial curve in the completed physical graph

The single shared definition of this packet.  For every actual `SliceCore v` the ambient pair
`ambientPair hv r = (valueRep hv r, angularRep hv r)` is formed on **every real radius** (no
piecewise gluing).  Membership in the accepted closed graph `closedGraph` is proved by cases:
at positive radius the pair is an actual core pair (`corePair_of_core`), at nonpositive radius both
accepted profiles vanish by the accepted positive compact radial localization
(`core_radial_localization`, `0 < c`), so the pair is the zero element of the submodule.
`jointCurve hv r : G` is the resulting subtype element; both projection equations hold by `rfl` on
all radii and the curve agrees with the accepted `corePoint` at positive radius.

Nothing here asserts smoothness of the subtype curve, a derivative identity, `CoreField`, an
admission instance or an energy identity; those are the packet's later modules. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularJointAdmission

open MeasureTheory Measure Set Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWCSliceJets
open KWAngularCarrier KWValueCarrier KWValueSmooth KWAngularSmooth
open KWAngularCoreUnique KWAngularCoreLinear KWAngularClosedGraph KWRegularityImports
open scoped ContDiff

variable {v : SliceCorrection}

/-- **The ambient pair curve** in `ValueL2 × AngularL2` (maximum product norm), every real radius. -/
noncomputable def ambientPair (hv : SliceCore v) (r : ℝ) : ValueL2 × AngularL2 :=
  (valueRep hv r, angularRep hv r)

theorem ambientPair_fst (hv : SliceCore v) (r : ℝ) : (ambientPair hv r).1 = valueRep hv r := rfl

theorem ambientPair_snd (hv : SliceCore v) (r : ℝ) : (ambientPair hv r).2 = angularRep hv r := rfl

/-- **Nonpositive radius**: both accepted profiles vanish, because the accepted localization
interval `[c, d]` has `0 < c`. -/
theorem ambientPair_eq_zero_of_nonpos (hv : SliceCore v) {r : ℝ} (hr : r ≤ 0) :
    ambientPair hv r = 0 := by
  obtain ⟨c, d, hc, _, hz, _, _⟩ := core_radial_localization hv
  have hr' : r ∉ Icc c d := fun h => by linarith [h.1]
  obtain ⟨h1, h2⟩ := hz r hr'
  exact Prod.ext h1 h2

/-- **Membership on every real radius**: an actual core pair at positive radius, the zero element
of the closed submodule otherwise. -/
theorem ambientPair_mem (hv : SliceCore v) (r : ℝ) : ambientPair hv r ∈ closedGraph := by
  rcases lt_or_le 0 r with hr | hr
  · exact mem_closedGraph_of_corePair (corePair_of_core hv hr)
  · rw [ambientPair_eq_zero_of_nonpos hv hr]
    exact closedGraph.zero_mem

/-- **The frozen joint curve**: one subtype-valued curve on all radii. -/
noncomputable def jointCurve (hv : SliceCore v) (r : ℝ) : G :=
  ⟨ambientPair hv r, ambientPair_mem hv r⟩

theorem jointCurve_val (hv : SliceCore v) (r : ℝ) :
    (jointCurve hv r : ValueL2 × AngularL2) = (valueRep hv r, angularRep hv r) := rfl

/-- **Value projection equation**, every real radius. -/
theorem J_jointCurve (hv : SliceCore v) (r : ℝ) : J (jointCurve hv r) = valueRep hv r := rfl

/-- **Angular projection equation**, every real radius. -/
theorem A_jointCurve (hv : SliceCore v) (r : ℝ) : A (jointCurve hv r) = angularRep hv r := rfl

/-- At positive radius the joint curve is the accepted core inclusion. -/
theorem jointCurve_eq_corePoint (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    jointCurve hv r = corePoint hv hr := rfl

/-- At nonpositive radius the joint curve is the zero element of `G`. -/
theorem jointCurve_eq_zero_of_nonpos (hv : SliceCore v) {r : ℝ} (hr : r ≤ 0) :
    jointCurve hv r = 0 :=
  Subtype.ext (ambientPair_eq_zero_of_nonpos hv hr)

/-- The ambient pair is `C^∞` in the product, from the accepted component smoothness. -/
theorem ambientPair_contDiff (hv : SliceCore v) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (ambientPair hv) :=
  (valueRep_contDiff hv).prodMk (angularRep_contDiff hv)

end KWAngularJointAdmission

#print axioms KWAngularJointAdmission.jointCurve
#print axioms KWAngularJointAdmission.ambientPair_mem
#print axioms KWAngularJointAdmission.ambientPair_contDiff
