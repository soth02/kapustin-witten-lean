import CoreRadiusNormalize
import CoreFixedRadiusLinear

/-! # Packet 010: the actual physical core graph is a linear subspace

`CorePair f a` (accepted 005) says that some actual `SliceCore` witness, sampled at some
positive radius, has value profile `f` and angular output `a`.  Two independent witnesses
may use two different radii.  This module proves, with no assumed normalization or
linearity, that the relation is closed under zero, addition and real scalars, and packages
it as the submodule `coreGraph` of the product `ValueL2 × AngularL2` (default product
norm; no Hilbert-sum norm or isometry is asserted).

Route.  Addition: extract the two witnesses `(v, r)` and `(w, t)`; rescale each field to
sampling radius `1` by the frozen componentwise dilation `rescaleToOne` (helper A: the
rescaled field is again a core and has the *same* value and angular representatives, the
angular half through accepted core uniqueness); then add the two normalized cores at the
common radius `1` (helper B: fixed-radius closure of `SliceCore` and of both
representatives, with the actual smooth-coefficient hypotheses for the derivative slots).
Scalars: `c • v` at the original radius, every real `c` including `0` and negatives.
This is the original core graph, not its closure; nothing here is a completed graph,
injectivity of the closure, symmetry, an estimate, an inverse, or KW existence. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularCoreLinear

open MeasureTheory Measure Set Metric Filter
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWCSliceJets
open KWAngularCarrier KWValueCarrier KWAngularCoreUnique KWRegularityImports
open scoped ContDiff

/-! ## 1. Every core pair has a radius-one witness -/

/-- **Normalization of the sampling radius.**  A core pair sampled at any positive radius is
also sampled at radius `1` by the rescaled core. -/
theorem corePair_iff_radius_one {f : ValueL2} {a : AngularL2} :
    CorePair f a ↔ ∃ (v : SliceCorrection) (hv : SliceCore v), valueRep hv 1 = f ∧ angularRep hv 1 = a := by
  constructor
  · rintro ⟨v, hv, r, hr, rfl, rfl⟩
    exact ⟨rescaleToOne r v, sliceCore_rescaleToOne hv hr, valueRep_rescaleToOne hv hr,
      angularRep_rescaleToOne hv hr⟩
  · rintro ⟨v, hv, hf, ha⟩
    exact ⟨v, hv, 1, one_pos, hf, ha⟩

/-! ## 2. The three literal closure conclusions -/

/-- **Zero.**  The zero field is a core at radius `1` with zero representatives. -/
theorem corePair_zero : CorePair (0 : ValueL2) (0 : AngularL2) :=
  ⟨0, sliceCore_zero, 1, one_pos, valueRep_zero 1, angularRep_zero 1⟩

/-- **Addition with independent radii.**  Both witnesses are normalized to radius `1` before
the fields are added; the sum is sampled at radius `1`. -/
theorem corePair_add {f g : ValueL2} {a b : AngularL2}
    (hf : CorePair f a) (hg : CorePair g b) : CorePair (f + g) (a + b) := by
  obtain ⟨v, hv, r, hr, rfl, rfl⟩ := hf
  obtain ⟨w, hw, t, ht, rfl, rfl⟩ := hg
  refine ⟨rescaleToOne r v + rescaleToOne t w,
    sliceCore_add (sliceCore_rescaleToOne hv hr) (sliceCore_rescaleToOne hw ht), 1, one_pos, ?_, ?_⟩
  · rw [valueRep_add, valueRep_rescaleToOne hv hr, valueRep_rescaleToOne hw ht]
  · rw [angularRep_add, angularRep_rescaleToOne hv hr, angularRep_rescaleToOne hw ht]

/-- **Scalars.**  Every real `c` (zero and negatives included); the original radius is kept. -/
theorem corePair_smul (c : ℝ) {f : ValueL2} {a : AngularL2}
    (h : CorePair f a) : CorePair (c • f) (c • a) := by
  obtain ⟨v, hv, r, hr, rfl, rfl⟩ := h
  exact ⟨c • v, sliceCore_smul c hv, r, hr, valueRep_smul c hv r, angularRep_smul c hv r⟩

theorem corePair_neg {f : ValueL2} {a : AngularL2} (h : CorePair f a) : CorePair (-f) (-a) := by
  simpa only [neg_one_smul] using corePair_smul (-1 : ℝ) h

theorem corePair_sub {f g : ValueL2} {a b : AngularL2}
    (hf : CorePair f a) (hg : CorePair g b) : CorePair (f - g) (a - b) := by
  simpa only [sub_eq_add_neg] using corePair_add hf (corePair_neg hg)

/-! ## 3. The core graph as a submodule of the product -/

/-- **The original core graph**, literal carrier `{p | CorePair p.1 p.2}`, as an `ℝ`-submodule of
`ValueL2 × AngularL2` (default product norm; not its closure). -/
def coreGraph : Submodule ℝ (ValueL2 × AngularL2) where
  carrier := {p | CorePair p.1 p.2}
  zero_mem' := corePair_zero
  add_mem' := fun hp hq => corePair_add hp hq
  smul_mem' := fun c _ hp => corePair_smul c hp

theorem mem_coreGraph_iff (p : ValueL2 × AngularL2) : p ∈ coreGraph ↔ CorePair p.1 p.2 := Iff.rfl

theorem coreGraph_carrier : (coreGraph : Set (ValueL2 × AngularL2)) = {p | CorePair p.1 p.2} := rfl

theorem mk_mem_coreGraph_iff (f : ValueL2) (a : AngularL2) : (f, a) ∈ coreGraph ↔ CorePair f a := Iff.rfl

/-- Membership unfolded to the accepted existential (witness and positive radius free). -/
theorem mem_coreGraph_iff_exists (p : ValueL2 × AngularL2) :
    p ∈ coreGraph ↔ ∃ (v : SliceCorrection) (hv : SliceCore v) (r : ℝ),
      0 < r ∧ valueRep hv r = p.1 ∧ angularRep hv r = p.2 := Iff.rfl

/-- Every actual core snapshot lies on the graph. -/
theorem core_mem_coreGraph {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    (valueRep hv r, angularRep hv r) ∈ coreGraph := corePair_of_core hv hr

/-- **Single-valuedness on the graph** (accepted 005), restated on the submodule. -/
theorem coreGraph_unique {f : ValueL2} {a b : AngularL2}
    (ha : (f, a) ∈ coreGraph) (hb : (f, b) ∈ coreGraph) : a = b := CorePair.unique ha hb

end KWAngularCoreLinear

#print axioms KWAngularCoreLinear.corePair_iff_radius_one
#print axioms KWAngularCoreLinear.corePair_zero
#print axioms KWAngularCoreLinear.corePair_add
#print axioms KWAngularCoreLinear.corePair_smul
#print axioms KWAngularCoreLinear.coreGraph
#print axioms KWAngularCoreLinear.mem_coreGraph_iff
#print axioms KWAngularCoreLinear.coreGraph_unique
