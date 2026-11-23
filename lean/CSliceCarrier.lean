import CSliceJets
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Sequences

/-! # The three-dimensional transverse carrier

The carrier is the **closure of the actual compact slice jets** inside
`L2(spatialMeasure; R^96)`, adapting the 048 energy-carrier construction to
the three-dimensional slice.  It is not an unconstrained product of jet slots:
membership is by approximation by literal `SliceCore` fields. -/

noncomputable section
set_option maxHeartbeats 800000
namespace KWCSliceCarrier

open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWCSliceJets
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWStaticKWAlgebra MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

/-! ## The slice core is a linear subspace -/

theorem sliceValue_add (v w : SliceCorrection) :
    sliceValue (v + w) = sliceValue v + sliceValue w := rfl

theorem sliceValue_smul (c : ℝ) (v : SliceCorrection) :
    sliceValue (c • v) = c • sliceValue v := rfl

theorem sliceCore_add (v w : SliceCorrection) (hv : SliceCore v) (hw : SliceCore w) :
    SliceCore (v + w) := by
  unfold SliceCore
  rw [sliceValue_add]
  have ht : tsupport (sliceValue v + sliceValue w) ⊆
      tsupport (sliceValue v) ∪ tsupport (sliceValue w) := tsupport_add
  refine ⟨hv.1.add hw.1, ?_, ht.trans (union_subset hv.2.2 hw.2.2)⟩
  exact (hv.2.1.union hw.2.1).of_isClosed_subset (isClosed_tsupport _) ht

theorem sliceCore_smul (c : ℝ) (v : SliceCorrection) (hv : SliceCore v) :
    SliceCore (c • v) := by
  unfold SliceCore
  rw [sliceValue_smul]
  have ht : tsupport (c • sliceValue v) ⊆ tsupport (sliceValue v) := by
    apply closure_mono
    intro z hz hzero
    apply hz
    change c • sliceValue v z = 0
    rw [hzero, smul_zero]
  exact ⟨hv.1.const_smul c, hv.2.1.of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans hv.2.2⟩

theorem sliceCore_zero : SliceCore (0 : SliceCorrection) := by
  refine ⟨?_, ?_, ?_⟩
  · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ : SpatialPoint => (0 : Fields × Fields))
    exact contDiff_const
  · change HasCompactSupport (0 : SpatialPoint → Fields × Fields)
    simp [HasCompactSupport, tsupport]
  · change tsupport (0 : SpatialPoint → Fields × Fields) ⊆ spatialH
    simp [tsupport]

theorem sliceCoefficient_add (v w : SliceCorrection) (z : SpatialPoint) (i : Slot) :
    sliceCoefficient (v + w) z i = sliceCoefficient v z i + sliceCoefficient w z i := by
  simp only [sliceCoefficient]; split <;> rfl

theorem sliceCoefficient_smul (c : ℝ) (v : SliceCorrection) (z : SpatialPoint) (i : Slot) :
    sliceCoefficient (c • v) z i = c * sliceCoefficient v z i := by
  simp only [sliceCoefficient]; split <;> rfl

/-! ## Linearity of the literal slice jet on the core -/

theorem sliceEnergyJet_add (v w : SliceCorrection) (hv : SliceCore v) (hw : SliceCore w)
    (z : SpatialPoint) :
    sliceEnergyJet (v + w) z = sliceEnergyJet v z + sliceEnergyJet w z := by
  ext idx
  rcases idx with ⟨a, i⟩
  refine Fin.cases ?_ (fun axis => ?_) a
  · change sliceEnergyJet (v + w) z (0, i) =
      sliceEnergyJet v z (0, i) + sliceEnergyJet w z (0, i)
    simp only [sliceEnergyJet_hardy, sliceCoefficient_add, add_div]
  · change sliceEnergyJet (v + w) z (axis.succ, i) =
      sliceEnergyJet v z (axis.succ, i) + sliceEnergyJet w z (axis.succ, i)
    rw [sliceEnergyJet_derivative, sliceEnergyJet_derivative, sliceEnergyJet_derivative]
    have ha := (sliceCoefficient_core v hv i).1
    have hb := (sliceCoefficient_core w hw i).1
    have hab := (sliceCoefficient_core (v + w) (sliceCore_add v w hv hw) i).1
    rw [congrFun (spatial_coord_eq_fderiv _ hab axis) z,
      congrFun (spatial_coord_eq_fderiv _ ha axis) z,
      congrFun (spatial_coord_eq_fderiv _ hb axis) z]
    have he : (fun q => sliceCoefficient (v + w) q i) =
        (fun q => sliceCoefficient v q i) + (fun q => sliceCoefficient w q i) := by
      funext q; simp [sliceCoefficient_add]
    rw [he]
    have hd := ((ha.differentiable (by simp) z).hasFDerivAt.add
      (hb.differentiable (by simp) z).hasFDerivAt).fderiv
    change fderiv ℝ ((fun q => sliceCoefficient v q i) +
      (fun q => sliceCoefficient w q i)) z = _ at hd
    rw [hd]
    rfl

theorem sliceEnergyJet_smul (c : ℝ) (v : SliceCorrection) (hv : SliceCore v)
    (z : SpatialPoint) :
    sliceEnergyJet (c • v) z = c • sliceEnergyJet v z := by
  ext idx
  rcases idx with ⟨a, i⟩
  refine Fin.cases ?_ (fun axis => ?_) a
  · change sliceEnergyJet (c • v) z (0, i) = c * sliceEnergyJet v z (0, i)
    simp only [sliceEnergyJet_hardy, sliceCoefficient_smul, mul_div_assoc]
  · change sliceEnergyJet (c • v) z (axis.succ, i) = c * sliceEnergyJet v z (axis.succ, i)
    rw [sliceEnergyJet_derivative, sliceEnergyJet_derivative]
    have ha := (sliceCoefficient_core v hv i).1
    have hac := (sliceCoefficient_core (c • v) (sliceCore_smul c v hv) i).1
    rw [congrFun (spatial_coord_eq_fderiv _ hac axis) z,
      congrFun (spatial_coord_eq_fderiv _ ha axis) z]
    have he : (fun q => sliceCoefficient (c • v) q i) =
        c • (fun q => sliceCoefficient v q i) := by
      funext q; simp [sliceCoefficient_smul]
    rw [he]
    have hd := ((ha.differentiable (by simp) z).hasFDerivAt.const_smul c).fderiv
    change fderiv ℝ (c • (fun q => sliceCoefficient v q i)) z = _ at hd
    rw [hd]
    rfl

theorem sliceEnergyJet_zero (z : SpatialPoint) :
    sliceEnergyJet (0 : SliceCorrection) z = 0 := by
  have hc (i : Slot) : (fun q : SpatialPoint => sliceCoefficient (0 : SliceCorrection) q i)
      = fun _ => (0 : ℝ) := by
    funext q; simp [sliceCoefficient]
  ext idx
  rcases idx with ⟨a, i⟩
  refine Fin.cases ?_ (fun axis => ?_) a
  · change sliceEnergyJet (0 : SliceCorrection) z (0, i) = 0
    rw [sliceEnergyJet_hardy]
    simp [sliceCoefficient]
  · change sliceEnergyJet (0 : SliceCorrection) z (axis.succ, i) = 0
    rw [sliceEnergyJet_derivative, hc i]
    simp [spatialCoordDeriv]

/-! ## The carrier: the closure of the actual slice core jets -/

def SliceRepresents (v : SliceCorrection) (X : SliceJetL2) : Prop :=
  (fun z => X z) =ᵐ[spatialMeasure] sliceEnergyJet v

def sliceCoreJets : Set SliceJetL2 :=
  {X | ∃ v : SliceCorrection, SliceCore v ∧ SliceRepresents v X}

theorem representative_unique (v : SliceCorrection) (hv : SliceCore v) (X : SliceJetL2)
    (hX : SliceRepresents v X) : X = sliceRepresentative v hv := by
  apply Lp.ext
  exact hX.trans (sliceRepresentative_represents v hv).symm

theorem representative_add (v w : SliceCorrection) (hv : SliceCore v) (hw : SliceCore w) :
    sliceRepresentative (v + w) (sliceCore_add v w hv hw) =
      sliceRepresentative v hv + sliceRepresentative w hw := by
  apply Lp.ext
  filter_upwards [sliceRepresentative_represents (v + w) (sliceCore_add v w hv hw),
    sliceRepresentative_represents v hv, sliceRepresentative_represents w hw,
    Lp.coeFn_add (sliceRepresentative v hv) (sliceRepresentative w hw)] with z hab ha hb he
  rw [hab, he, Pi.add_apply, ha, hb, sliceEnergyJet_add v w hv hw z]

theorem representative_smul (c : ℝ) (v : SliceCorrection) (hv : SliceCore v) :
    sliceRepresentative (c • v) (sliceCore_smul c v hv) = c • sliceRepresentative v hv := by
  apply Lp.ext
  filter_upwards [sliceRepresentative_represents (c • v) (sliceCore_smul c v hv),
    sliceRepresentative_represents v hv,
    Lp.coeFn_smul c (sliceRepresentative v hv)] with z hcv hv' hc
  rw [hcv, hc, Pi.smul_apply, hv', sliceEnergyJet_smul c v hv z]

theorem zero_mem_sliceCoreJets : (0 : SliceJetL2) ∈ sliceCoreJets := by
  refine ⟨0, sliceCore_zero, ?_⟩
  filter_upwards [Lp.coeFn_zero SliceJetValue (2 : ℝ≥0∞) spatialMeasure] with z hz
  simpa [sliceEnergyJet_zero] using hz

def sliceCoreSubmodule : Submodule ℝ SliceJetL2 where
  carrier := sliceCoreJets
  zero_mem' := zero_mem_sliceCoreJets
  add_mem' := by
    rintro X Y ⟨v, hv, hX⟩ ⟨w, hw, hY⟩
    have hX' := representative_unique v hv X hX
    have hY' := representative_unique w hw Y hY
    refine ⟨v + w, sliceCore_add v w hv hw, ?_⟩
    rw [hX', hY', ← representative_add]
    exact sliceRepresentative_represents _ _
  smul_mem' := by
    rintro c X ⟨v, hv, hX⟩
    have hX' := representative_unique v hv X hX
    refine ⟨c • v, sliceCore_smul c v hv, ?_⟩
    rw [hX', ← representative_smul]
    exact sliceRepresentative_represents _ _

/-- **The transverse carrier**: the closure of the literal compact slice jets. -/
def sliceCarrier : Submodule ℝ SliceJetL2 := sliceCoreSubmodule.topologicalClosure

abbrev SliceCarrier := ↥sliceCarrier

theorem sliceCarrier_closed : IsClosed (sliceCarrier : Set SliceJetL2) :=
  sliceCoreSubmodule.isClosed_topologicalClosure

instance : CompleteSpace SliceCarrier := sliceCarrier_closed.completeSpace_coe

def sliceCoreElement (v : SliceCorrection) (hv : SliceCore v) : SliceCarrier :=
  ⟨sliceRepresentative v hv,
    sliceCoreSubmodule.le_topologicalClosure ⟨v, hv, sliceRepresentative_represents v hv⟩⟩

theorem sliceCoreElement_val (v : SliceCorrection) (hv : SliceCore v) :
    (sliceCoreElement v hv).val = sliceRepresentative v hv := rfl

theorem carrier_norm (X : SliceCarrier) : ‖X‖ = ‖X.val‖ := rfl

/-- **The carrier norm of a core element is the literal 062 transverse energy.** -/
theorem sliceCoreElement_norm_sq (v : SliceCorrection) (hv : SliceCore v) :
    ‖sliceCoreElement v hv‖ ^ 2 = ∫ z, spatialDensity v z ∂spatialMeasure :=
  sliceRepresentative_norm_sq v hv

def carrierInclusion : SliceCarrier →L[ℝ] SliceJetL2 := sliceCarrier.subtypeL

theorem inclusion_apply (X : SliceCarrier) : carrierInclusion X = X.val := rfl

/-- **Dense core**: every carrier element is a limit of actual compact slice
jets, with canonical representatives. -/
theorem core_sequence (X : SliceCarrier) :
    ∃ v : ℕ → SliceCorrection, ∃ hv : ∀ n, SliceCore (v n),
      Tendsto (fun n => sliceCoreElement (v n) (hv n)) atTop (𝓝 X) := by
  classical
  have hmem : X.val ∈ closure (sliceCoreJets : Set SliceJetL2) := by
    simpa [sliceCarrier, Submodule.topologicalClosure_coe] using X.property
  obtain ⟨j, hj, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose v hv hrep using hj
  have he : ∀ n, j n = sliceRepresentative (v n) (hv n) :=
    fun n => representative_unique (v n) (hv n) (j n) (hrep n)
  refine ⟨v, hv, ?_⟩
  apply tendsto_subtype_rng.mpr
  simpa only [sliceCoreElement_val, ← he] using hlim

theorem core_dense :
    DenseRange (fun v : {v : SliceCorrection // SliceCore v} =>
      sliceCoreElement v.val v.property) := by
  intro X
  obtain ⟨v, hv, hseq⟩ := core_sequence X
  apply mem_closure_of_tendsto hseq
  exact Filter.Eventually.of_forall (fun n => ⟨⟨v n, hv n⟩, rfl⟩)

end KWCSliceCarrier

#print axioms KWCSliceCarrier.sliceEnergyJet_add
#print axioms KWCSliceCarrier.sliceCoreElement_norm_sq
#print axioms KWCSliceCarrier.core_dense
