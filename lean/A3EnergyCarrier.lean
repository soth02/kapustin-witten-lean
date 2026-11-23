import A3CoreLinear
import Mathlib.Topology.Sequences
noncomputable section
namespace KWA3EnergyCarrier
open KWTargetPerturbation KWA2CoreSobolev KWRegularityImports KWCoreEnergyFinite
open KWA3CoreLinear MeasureTheory Set Filter
open scoped Topology ENNReal

/-- The submodule uses exactly the existing actual-core jet set. -/
def coreSubmodule (nu : ℝ) : Submodule ℝ JetL2 where
  carrier := coreJets nu
  zero_mem' := zero_mem_coreJets nu
  add_mem' := by
    rintro X Y ⟨v,hv,hX⟩ ⟨w,hw,hY⟩
    have hX' := representative_unique nu v hv X hX
    have hY' := representative_unique nu w hw Y hY
    refine ⟨v+w,core_add v w hv hw,?_⟩
    rw [hX',hY',←representative_add]
    exact coreRepresentative_represents _ _ _
  smul_mem' := by
    rintro c X ⟨v,hv,hX⟩
    have hX' := representative_unique nu v hv X hX
    refine ⟨c • v,core_smul c v hv,?_⟩
    rw [hX',←representative_smul]
    exact coreRepresentative_represents _ _ _

/-- This submodule has definitionally the original043 closure as its carrier. -/
def carrierSubmodule (nu : ℝ) : Submodule ℝ JetL2 := (coreSubmodule nu).topologicalClosure

theorem carrier_set (nu : ℝ) : (carrierSubmodule nu : Set JetL2)=EnergyCarrier nu := rfl

instance carrierNormedAddCommGroup (nu : ℝ) : NormedAddCommGroup (EnergyCarrier nu) :=
  inferInstanceAs (NormedAddCommGroup (carrierSubmodule nu))
instance carrierNormedSpace (nu : ℝ) : NormedSpace ℝ (EnergyCarrier nu) :=
  inferInstanceAs (NormedSpace ℝ (carrierSubmodule nu))

def carrierInclusion (nu : ℝ) : EnergyCarrier nu →L[ℝ] JetL2 := (carrierSubmodule nu).subtypeL

def coreElement (nu : ℝ) (v : Correction) (hv : Core v) : EnergyCarrier nu :=
  ⟨coreRepresentative nu v hv,coreRepresentative_mem_carrier nu v hv⟩

theorem inclusion_apply (nu : ℝ) (X : EnergyCarrier nu) : carrierInclusion nu X=X.val := rfl

theorem coreElement_val (nu : ℝ) (v : Correction) (hv : Core v) :
    (coreElement nu v hv).val=coreRepresentative nu v hv := rfl

theorem carrier_norm (nu : ℝ) (X : EnergyCarrier nu) : ‖X‖=‖X.val‖ := rfl

theorem inclusion_isometry (nu : ℝ) : Isometry (carrierInclusion nu) :=
  isometry_iff_dist_eq.mpr (fun _ _=>rfl)

theorem carrier_closed (nu : ℝ) : IsClosed (EnergyCarrier nu : Set JetL2) := isClosed_closure

/-- Every element of the original carrier is a limit of actual core fields,
with canonical representatives, not arbitrary jets in an invented completion. -/
theorem core_sequence (nu : ℝ) (X : EnergyCarrier nu) :
    ∃v : ℕ→Correction, ∃hv : ∀n, Core (v n),
      Tendsto (fun n=>coreElement nu (v n) (hv n)) atTop (𝓝 X) := by
  classical
  obtain ⟨j,hj,hlim⟩ := mem_closure_iff_seq_limit.mp X.property
  choose v hv hrep using hj
  have he : ∀n, j n=coreRepresentative nu (v n) (hv n) :=
    fun n=>representative_unique nu (v n) (hv n) (j n) (hrep n)
  refine ⟨v,hv,?_⟩
  apply tendsto_subtype_rng.mpr
  simpa only [coreElement_val,←he] using hlim

theorem core_dense (nu : ℝ) :
    DenseRange (fun v : {v : Correction // Core v} => coreElement nu v.val v.property) := by
  intro X
  obtain ⟨v,hv,hseq⟩ := core_sequence nu X
  apply mem_closure_of_tendsto hseq
  exact Filter.Eventually.of_forall (fun n=>⟨⟨v n,hv n⟩,rfl⟩)

theorem coreElement_add (nu : ℝ) (v w : Correction) (hv : Core v) (hw : Core w) :
    coreElement nu (v+w) (core_add v w hv hw)=coreElement nu v hv+coreElement nu w hw := by
  apply Subtype.ext
  exact representative_add nu v w hv hw

theorem coreElement_smul (nu c : ℝ) (v : Correction) (hv : Core v) :
    coreElement nu (c • v) (core_smul c v hv)=c • coreElement nu v hv := by
  apply Subtype.ext
  exact representative_smul nu c v hv

theorem coreElement_energy (nu : ℝ) (v : Correction) (hv : Core v) :
    ‖coreElement nu v hv‖ₑ=KWTargetEnergy.weightedEnergy nu v := by
  exact coreRepresentative_norm nu v hv

theorem carrier_complete (nu : ℝ) : CompleteSpace (EnergyCarrier nu) := inferInstance

/-- Uniqueness is on the literal energy carrier; no ambient-L2 uniqueness is asserted. -/
theorem extension_unique (nu : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T S : EnergyCarrier nu →L[ℝ] E)
    (h : ∀v : Correction, ∀hv : Core v, T (coreElement nu v hv)=S (coreElement nu v hv)) :
    T=S := by
  apply ContinuousLinearMap.ext
  intro X
  obtain ⟨v,hv,hseq⟩ := core_sequence nu X
  have hT := T.continuous.continuousAt.tendsto.comp hseq
  have hS := S.continuous.continuousAt.tendsto.comp hseq
  have he : (fun n=>T (coreElement nu (v n) (hv n)))=
      (fun n=>S (coreElement nu (v n) (hv n))) := funext (fun n=>h (v n) (hv n))
  change Tendsto (fun n=>T (coreElement nu (v n) (hv n))) atTop (𝓝 (T X)) at hT
  rw [he] at hT
  exact tendsto_nhds_unique hT hS

end KWA3EnergyCarrier
