import CPhysConeEnergy
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Contract C1 (review 109): the E3 carrier as the closure of the jet image of SliceCore

Value type (review 109 D1): every object here is the REAL 24-component form.  A slice
field is `SliceCorrection` (24 real slots, `KWRegularityImports.Slot`), and the jet
`KWCSliceJets.sliceEnergyJet` has 96 real coefficients: per slot one Hardy coefficient
`v / z 2` and the three literal spatial coordinate derivatives.  Complexification transfer
(not formalized here): a `C^24`-valued C3 field is `a + i b` with `a, b` real 24-component
fields, and `‖a + i b‖²_E3 = ‖a‖²_E3 + ‖b‖²_E3` slotwise, so `E3(C^24) = E3 ⊗_ℝ ℂ`
(the real carrier below, twice, with the complex structure `(a,b) ↦ (-b,a)`).

Reused corpus objects (no redefinition): `SliceCore`, `spatialDensity`, `spatialMeasure`,
`sliceEnergyJet`, `SliceJetL2`, `sliceRepresentative` (the `MemLp.toLp` element). -/

noncomputable section
namespace KWE3JetCarrier121

open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy KWCSliceJets
open KWRegularityImports MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

/-! ## SliceCore is a linear subspace of real slice fields -/

theorem sliceValue_add (v w : SliceCorrection) :
    sliceValue (v + w) = sliceValue v + sliceValue w := rfl

theorem sliceValue_smul (c : ℝ) (v : SliceCorrection) :
    sliceValue (c • v) = c • sliceValue v := rfl

theorem sliceCore_zero : SliceCore 0 := by
  have h0 : sliceValue (0 : SliceCorrection) = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; exact contDiff_const
  · rw [h0]; exact HasCompactSupport.zero
  · rw [h0]; intro z hz; simp [tsupport] at hz

theorem sliceCore_add {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w) :
    SliceCore (v + w) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sliceValue_add]; exact hv.1.add hw.1
  · rw [sliceValue_add]; exact hv.2.1.add hw.2.1
  · rw [sliceValue_add]
    exact fun z hz => union_subset hv.2.2 hw.2.2 (tsupport_add hz)

theorem sliceCore_smul (c : ℝ) {v : SliceCorrection} (hv : SliceCore v) :
    SliceCore (c • v) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sliceValue_smul]; exact hv.1.const_smul c
  · rw [sliceValue_smul]; exact hv.2.1.mono (Function.support_const_smul_subset c _)
  · rw [sliceValue_smul]
    exact (closure_mono (Function.support_const_smul_subset c _)).trans hv.2.2

/-! ## Linearity of the literal jet on SliceCore -/

theorem sliceCoefficient_add (v w : SliceCorrection) (z : SpatialPoint) (i : Slot) :
    sliceCoefficient (v + w) z i = sliceCoefficient v z i + sliceCoefficient w z i := by
  unfold sliceCoefficient; split_ifs <;> rfl

theorem sliceCoefficient_smul (c : ℝ) (v : SliceCorrection) (z : SpatialPoint) (i : Slot) :
    sliceCoefficient (c • v) z i = c * sliceCoefficient v z i := by
  unfold sliceCoefficient; split_ifs <;> rfl

theorem spatialCoordDeriv_add (f g : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (z : SpatialPoint) (a : Fin 3) :
    spatialCoordDeriv (fun q => f q + g q) z a =
      spatialCoordDeriv f z a + spatialCoordDeriv g z a := by
  have h1 := congrFun (spatial_coord_eq_fderiv (fun q => f q + g q) (hf.add hg) a) z
  have h2 := congrFun (spatial_coord_eq_fderiv f hf a) z
  have h3 := congrFun (spatial_coord_eq_fderiv g hg a) z
  rw [h1, h2, h3, fderiv_add (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  rfl

theorem spatialCoordDeriv_smul (c : ℝ) (f : SpatialPoint → ℝ) (z : SpatialPoint) (a : Fin 3) :
    spatialCoordDeriv (fun q => c * f q) z a = c * spatialCoordDeriv f z a := by
  unfold spatialCoordDeriv
  exact deriv_const_mul_field c

theorem sliceEnergyJet_add {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (z : SpatialPoint) :
    sliceEnergyJet (v + w) z = sliceEnergyJet v z + sliceEnergyJet w z := by
  refine PiLp.ext (fun j => ?_)
  obtain ⟨c, i⟩ := j
  have hcf : (fun q => sliceCoefficient (v + w) q i) =
      fun q => sliceCoefficient v q i + sliceCoefficient w q i :=
    funext (fun q => sliceCoefficient_add v w q i)
  by_cases hc : c.val = 0
  · have hc' : c = 0 := Fin.ext hc
    simp [sliceEnergyJet, hc', sliceCoefficient_add, add_div]
  · simp only [sliceEnergyJet, hc, PiLp.add_apply, WithLp.equiv_symm_pi_apply, dif_neg,
      not_false_eq_true]
    rw [hcf]
    exact spatialCoordDeriv_add _ _ (sliceCoefficient_core v hv i).1
      (sliceCoefficient_core w hw i).1 z _

theorem sliceEnergyJet_smul (c : ℝ) (v : SliceCorrection) (z : SpatialPoint) :
    sliceEnergyJet (c • v) z = c • sliceEnergyJet v z := by
  refine PiLp.ext (fun j => ?_)
  obtain ⟨d, i⟩ := j
  have hcf : (fun q => sliceCoefficient (c • v) q i) =
      fun q => c * sliceCoefficient v q i :=
    funext (fun q => sliceCoefficient_smul c v q i)
  by_cases hd : d.val = 0
  · have hd' : d = 0 := Fin.ext hd
    simp [sliceEnergyJet, hd', sliceCoefficient_smul, mul_div_assoc]
  · simp only [sliceEnergyJet, hd, PiLp.smul_apply, WithLp.equiv_symm_pi_apply, dif_neg,
      not_false_eq_true, smul_eq_mul]
    rw [hcf]
    exact spatialCoordDeriv_smul c _ z _

/-! ## The jet map into L2 (the `MemLp.toLp` element) is linear -/

theorem sliceRepresentative_add {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w) :
    sliceRepresentative (v + w) (sliceCore_add hv hw) =
      sliceRepresentative v hv + sliceRepresentative w hw := by
  apply Lp.ext
  filter_upwards [sliceRepresentative_represents (v + w) (sliceCore_add hv hw),
    sliceRepresentative_represents v hv, sliceRepresentative_represents w hw,
    Lp.coeFn_add (sliceRepresentative v hv) (sliceRepresentative w hw)] with z h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3, sliceEnergyJet_add hv hw]

theorem sliceRepresentative_smul (c : ℝ) {v : SliceCorrection} (hv : SliceCore v) :
    sliceRepresentative (c • v) (sliceCore_smul c hv) = c • sliceRepresentative v hv := by
  apply Lp.ext
  filter_upwards [sliceRepresentative_represents (c • v) (sliceCore_smul c hv),
    sliceRepresentative_represents v hv,
    Lp.coeFn_smul c (sliceRepresentative v hv)] with z h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, sliceEnergyJet_smul]

/-! ## The jet image and its closure E3 -/

/-- The jet image of the literal SliceCore (review 109 contract C1). -/
def jetImage : Submodule ℝ SliceJetL2 where
  carrier := {X | ∃ v : SliceCorrection, ∃ hv : SliceCore v, sliceRepresentative v hv = X}
  zero_mem' := by
    refine ⟨(0 : ℝ) • (0 : SliceCorrection), sliceCore_smul 0 sliceCore_zero, ?_⟩
    rw [sliceRepresentative_smul 0 sliceCore_zero, zero_smul]
  add_mem' := by
    rintro X Y ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨v + w, sliceCore_add hv hw, sliceRepresentative_add hv hw⟩
  smul_mem' := by
    rintro c X ⟨v, hv, rfl⟩
    exact ⟨c • v, sliceCore_smul c hv, sliceRepresentative_smul c hv⟩

/-- **The E3 carrier**: the topological closure of the jet image in the L2 jet space. -/
def E3 : Submodule ℝ SliceJetL2 := jetImage.topologicalClosure

theorem E3_isClosed : IsClosed (E3 : Set SliceJetL2) :=
  Submodule.isClosed_topologicalClosure _

instance E3_complete : CompleteSpace E3 := E3_isClosed.completeSpace_coe

/-- The jet map `SliceCore → E3`. -/
def coreElement (v : SliceCorrection) (hv : SliceCore v) : E3 :=
  ⟨sliceRepresentative v hv, jetImage.le_topologicalClosure ⟨v, hv, rfl⟩⟩

theorem coreElement_val (v : SliceCorrection) (hv : SliceCore v) :
    (coreElement v hv : SliceJetL2) = sliceRepresentative v hv := rfl

/-- Anchor: the jet element is a.e. the literal 96-coefficient jet of `v`. -/
theorem coreElement_represents (v : SliceCorrection) (hv : SliceCore v) :
    (fun z => (coreElement v hv : SliceJetL2) z) =ᵐ[spatialMeasure] sliceEnergyJet v :=
  sliceRepresentative_represents v hv

/-- **Norm identity**: `‖jet v‖² = ∫ spatialDensity v` over the actual half-space measure. -/
theorem coreElement_norm_sq (v : SliceCorrection) (hv : SliceCore v) :
    ‖coreElement v hv‖ ^ 2 = ∫ z, spatialDensity v z ∂spatialMeasure :=
  sliceRepresentative_norm_sq v hv

theorem coreElement_add {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w) :
    coreElement (v + w) (sliceCore_add hv hw) = coreElement v hv + coreElement w hw :=
  Subtype.ext (sliceRepresentative_add hv hw)

theorem coreElement_smul (c : ℝ) {v : SliceCorrection} (hv : SliceCore v) :
    coreElement (c • v) (sliceCore_smul c hv) = c • coreElement v hv :=
  Subtype.ext (sliceRepresentative_smul c hv)

/-- The jet image is dense in E3 (so E3 is the completion of (SliceCore, ‖·‖_E3)). -/
theorem coreElement_denseRange :
    DenseRange (fun v : {v : SliceCorrection // SliceCore v} => coreElement v.1 v.2) := by
  intro X
  have hX : (X : SliceJetL2) ∈ closure (jetImage : Set SliceJetL2) := X.2
  rw [mem_closure_iff_seq_limit] at hX
  obtain ⟨x, hx, hlim⟩ := hX
  choose v hv hrep using hx
  have hseq : Tendsto (fun n => coreElement (v n) (hv n)) atTop (𝓝 X) := by
    apply tendsto_subtype_rng.mpr
    simpa only [coreElement_val, hrep] using hlim
  exact mem_closure_of_tendsto hseq
    (Filter.Eventually.of_forall (fun n => ⟨⟨v n, hv n⟩, rfl⟩))

/-! ## Realization E3 → L2_loc: v = y f, with f read off the Hardy slot -/

def hardyProjLin : SliceJetValue →ₗ[ℝ] EuclideanSpace ℝ Slot where
  toFun x := (WithLp.equiv 2 (Slot → ℝ)).symm (fun i => x (0, i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Hardy-slot projection of a jet value (the 24 coefficients `v / y`). -/
def hardyProj : SliceJetValue →L[ℝ] EuclideanSpace ℝ Slot :=
  LinearMap.toContinuousLinearMap hardyProjLin

/-- The Hardy part `f = v / y` of an L2 jet, as an L2 element. -/
def hardyPart : SliceJetL2 →L[ℝ] Lp (EuclideanSpace ℝ Slot) 2 spatialMeasure :=
  hardyProj.compLpL 2 spatialMeasure

/-- The realization `v = y f` of an E3 element. -/
def realize (X : E3) (z : SpatialPoint) : EuclideanSpace ℝ Slot :=
  z 2 • hardyPart (X : SliceJetL2) z

theorem realize_add (X Y : E3) :
    realize (X + Y) =ᵐ[spatialMeasure] realize X + realize Y := by
  have h := Lp.coeFn_add (hardyPart (X : SliceJetL2)) (hardyPart (Y : SliceJetL2))
  filter_upwards [h] with z hz
  simp only [realize, Submodule.coe_add, map_add, Pi.add_apply]
  rw [hz, Pi.add_apply, smul_add]

theorem realize_smul (c : ℝ) (X : E3) :
    realize (c • X) =ᵐ[spatialMeasure] c • realize X := by
  have h := Lp.coeFn_smul c (hardyPart (X : SliceJetL2))
  filter_upwards [h] with z hz
  simp only [realize, Submodule.coe_smul, map_smul, Pi.smul_apply]
  rw [hz, Pi.smul_apply, smul_comm]

/-- **L2_loc**: the realization is square integrable on every compact set of the
closed half-space (for the actual measure `spatialMeasure`). -/
theorem realize_memLp_compact (X : E3) {K : Set SpatialPoint} (hK : IsCompact K) :
    MemLp (realize X) 2 (spatialMeasure.restrict K) := by
  have hf : MemLp (fun z => (hardyPart (X : SliceJetL2) : SpatialPoint → EuclideanSpace ℝ Slot) z)
      2 (spatialMeasure.restrict K) :=
    (Lp.memLp (hardyPart (X : SliceJetL2))).restrict K
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_apply (2 : Fin 3)).continuousOn
  have hφ : MemLp (fun z : SpatialPoint => z 2) ∞ (spatialMeasure.restrict K) :=
    memLp_top_of_bound (continuous_apply (2 : Fin 3)).aestronglyMeasurable C
      (by
        filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
        exact hC z hz)
  have h : MemLp ((fun z : SpatialPoint => z 2) •
      (fun z => (hardyPart (X : SliceJetL2) : SpatialPoint → EuclideanSpace ℝ Slot) z))
      2 (spatialMeasure.restrict K) :=
    MemLp.smul (p := ∞) (q := 2) (r := 2) hf hφ
  have he : realize X = (fun z : SpatialPoint => z 2) •
      (fun z => (hardyPart (X : SliceJetL2) : SpatialPoint → EuclideanSpace ℝ Slot) z) := by
    funext z; rfl
  rw [he]; exact h

/-- Anchor (E3_as_yf on the core): the realization of the jet of a SliceCore field is
a.e. the literal 24 coefficients of that field. -/
theorem realize_coreElement (v : SliceCorrection) (hv : SliceCore v) :
    realize (coreElement v hv) =ᵐ[spatialMeasure]
      fun z => (WithLp.equiv 2 (Slot → ℝ)).symm (fun i => sliceCoefficient v z i) := by
  have hH : ∀ᵐ z ∂spatialMeasure, z ∈ spatialH :=
    ae_restrict_mem (measurableSet_lt measurable_const (measurable_pi_apply 2))
  have hc := hardyProj.coeFn_compLpL (p := 2) (μ := spatialMeasure)
    (sliceRepresentative v hv)
  filter_upwards [hH, hc, sliceRepresentative_represents v hv] with z hz h1 h2
  have hy : z 2 ≠ 0 := ne_of_gt hz
  refine PiLp.ext (fun i => ?_)
  simp only [realize, coreElement_val, hardyPart]
  rw [h1, h2]
  simp only [hardyProj, LinearMap.coe_toContinuousLinearMap', hardyProjLin, LinearMap.coe_mk,
    AddHom.coe_mk, PiLp.smul_apply, WithLp.equiv_symm_pi_apply, sliceEnergyJet_hardy,
    smul_eq_mul]
  field_simp

end KWE3JetCarrier121

#print axioms KWE3JetCarrier121.coreElement_norm_sq
#print axioms KWE3JetCarrier121.coreElement_add
#print axioms KWE3JetCarrier121.coreElement_smul
#print axioms KWE3JetCarrier121.coreElement_denseRange
#print axioms KWE3JetCarrier121.realize_memLp_compact
#print axioms KWE3JetCarrier121.realize_coreElement
#print axioms KWE3JetCarrier121.realize_add
#print axioms KWE3JetCarrier121.realize_smul
#print axioms KWE3JetCarrier121.E3_complete
