import A2CoreL4
noncomputable section
set_option maxHeartbeats 800000
namespace KWA2EnergyL4
open KWTargetPerturbation KWTargetEnergy KWStaticKWAlgebra KWA2CoreSobolev
open KWRegularityImports KWA3CoreLinear KWA3EnergyCarrier KWA3StaticCoreLinear
open KWA2CoreL4 KWA3GraphInverse MeasureTheory Set Filter
open scoped ENNReal Topology

private theorem coreElement_zero (nu : ℝ) : coreElement nu 0 core_zero=0 := by
  simpa only [zero_smul] using coreElement_smul nu 0 0 core_zero

private def valueGraph (nu : ℝ) : Submodule ℝ (StateL4×EnergyCarrier nu) where
  carrier := {z | ∃u : Correction, ∃hu : Core u, z=(coreValue nu u hu,coreElement nu u hu)}
  zero_mem' := by
    refine ⟨0,core_zero,?_⟩
    rw [coreValue_zero,coreElement_zero]
    rfl
  add_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    refine ⟨u+v,core_add u v hu hv,?_⟩
    rw [coreValue_add nu u v hu hv,coreElement_add nu u v hu hv]
    rfl
  smul_mem' := by
    rintro c _ ⟨u,hu,rfl⟩
    refine ⟨c • u,core_smul c u hu,?_⟩
    rw [coreValue_smul nu c u hu,coreElement_smul nu c u hu]
    rfl

private theorem bounded_extension (nu : ℝ) :
    ∃T : EnergyCarrier nu →L[ℝ]StateL4, ‖T‖≤(sobolevConstant:ℝ) ∧
      ∀u : Correction, ∀hu : Core u, T (coreElement nu u hu)=coreValue nu u hu := by
  let G := (valueGraph nu).topologicalClosure
  have hG : IsClosed (G:Set (StateL4×EnergyCarrier nu)) := Submodule.isClosed_topologicalClosure _
  have hc : ∀z∈G, ‖z.1‖≤(sobolevConstant:ℝ)*‖z.2‖ := by
    have hclosed : IsClosed {z : StateL4×EnergyCarrier nu | ‖z.1‖≤(sobolevConstant:ℝ)*‖z.2‖} :=
      isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm)
    have hsub : (valueGraph nu : Set (StateL4×EnergyCarrier nu)) ⊆
        {z | ‖z.1‖≤(sobolevConstant:ℝ)*‖z.2‖} := by
      rintro z ⟨u,hu,rfl⟩
      exact coreValue_bound nu u hu
    exact closure_minimal hsub hclosed
  have hcore (u : Correction) (hu : Core u) : (coreValue nu u hu,coreElement nu u hu)∈G :=
    (valueGraph nu).le_topologicalClosure ⟨u,hu,rfl⟩
  have hd : DenseRange (fun z : G => z.val.2) := by
    intro X
    apply closure_mono (s:=Set.range (fun u : {u : Correction // Core u}=>coreElement nu u.val u.property)) _
      (core_dense nu X)
    rintro _ ⟨u,rfl⟩
    exact ⟨⟨(coreValue nu u.val u.property,coreElement nu u.val u.property),hcore _ _⟩,rfl⟩
  obtain ⟨T,hT,_hmem,hu⟩ := inverse_exists G hG (sobolevConstant:ℝ) sobolevConstant.property hc hd
  exact ⟨T,hT,fun u hu'=>(hu _ _ (hcore u hu')).symm⟩

/-- Bounded linear extension of the actual weighted core value into L4.
This definition retains the literal energy carrier; injectivity of this
map is not asserted here. -/
def weightedValueMap (nu : ℝ) : EnergyCarrier nu →L[ℝ]StateL4 :=
  Classical.choose (bounded_extension nu)

theorem weightedValueMap_norm (nu : ℝ) : ‖weightedValueMap nu‖≤(sobolevConstant:ℝ) :=
  (Classical.choose_spec (bounded_extension nu)).1

theorem weightedValueMap_core (nu : ℝ) (u : Correction) (hu : Core u) :
    weightedValueMap nu (coreElement nu u hu)=coreValue nu u hu :=
  (Classical.choose_spec (bounded_extension nu)).2 u hu

theorem weightedValueMap_represents (nu : ℝ) (u : Correction) (hu : Core u) :
    (fun p=>weightedValueMap nu (coreElement nu u hu) p)=ᵐ[halfSpaceMeasure]
      correctionValue (weightedCorrection nu u) := by
  rw [weightedValueMap_core]
  exact coreValue_represents nu u hu

theorem weightedValueMap_unique (nu : ℝ) (T : EnergyCarrier nu →L[ℝ]StateL4)
    (hT : ∀u : Correction, ∀hu : Core u,
      (fun p=>T (coreElement nu u hu) p)=ᵐ[halfSpaceMeasure] correctionValue (weightedCorrection nu u)) :
    T=weightedValueMap nu := by
  apply extension_unique nu T (weightedValueMap nu)
  intro u hu
  exact Lp.ext ((hT u hu).trans (weightedValueMap_represents nu u hu).symm)

end KWA2EnergyL4
