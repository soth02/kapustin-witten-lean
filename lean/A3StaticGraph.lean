import A3StaticClosable
import A3StaticCoreLinear
noncomputable section
namespace KWA3StaticGraph
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWA2CoreSobolev KWRegularityImports KWCoreEnergyFinite KWA3OutputL2 KWA3StaticCore
open KWA3EnergyCarrier KWA3CoreLinear KWA3StaticClosable KWA3StaticCoreLinear
open MeasureTheory Set Filter
open scoped Topology ENNReal

private theorem element_zero (nu : ℝ) : coreElement nu 0 core_zero=0 := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [coreRepresentative_represents nu 0 core_zero,
    Lp.coeFn_zero JetValue (2:ℝ≥0∞) halfSpaceMeasure] with p hp hz
  rw [energyJet_zero] at hp
  simpa only [Pi.zero_apply] using hp.trans hz.symm

/-- Literal pairs from actual compact interior corrections. -/
def coreGraph (d : Data) (hs : ScalarSmooth d) (nu : ℝ) :
    Submodule ℝ (EnergyCarrier nu × OutputL2) where
  carrier := {z | ∃u : Correction, ∃hu : Core u,
    z=(coreElement nu u hu,staticCoreOutput d hs nu u hu)}
  zero_mem' := by
    refine ⟨0,core_zero,?_⟩
    rw [element_zero,staticCoreOutput_zero]
    rfl
  add_mem' := by
    rintro X Y ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    refine ⟨u+v,core_add u v hu hv,?_⟩
    rw [coreElement_add nu u v hu hv,staticCoreOutput_add d hs nu u v hu hv]
    rfl
  smul_mem' := by
    rintro c X ⟨u,hu,rfl⟩
    refine ⟨c • u,core_smul c u hu,?_⟩
    rw [coreElement_smul nu c u hu,staticCoreOutput_smul d hs nu c u hu]
    rfl

/-- Closure of the actual core graph, without asserting full energy domain. -/
def closedGraph (d : Data) (hs : ScalarSmooth d) (nu : ℝ) :
    Submodule ℝ (EnergyCarrier nu × OutputL2) := (coreGraph d hs nu).topologicalClosure

theorem closed_graph (d : Data) (hs : ScalarSmooth d) (nu : ℝ) :
    IsClosed (closedGraph d hs nu : Set (EnergyCarrier nu × OutputL2)) :=
  Submodule.isClosed_topologicalClosure _

theorem core_pair_mem (d : Data) (hs : ScalarSmooth d) (nu : ℝ)
    (u : Correction) (hu : Core u) :
    (coreElement nu u hu,staticCoreOutput d hs nu u hu)∈closedGraph d hs nu :=
  (coreGraph d hs nu).le_topologicalClosure ⟨u,hu,rfl⟩

/-- Both the energy input and actual static output converge along the same
sequence of genuine core fields. -/
theorem graph_sequence (d : Data) (hs : ScalarSmooth d) (nu : ℝ)
    (X : EnergyCarrier nu) (f : OutputL2) (h : (X,f)∈closedGraph d hs nu) :
    ∃u : ℕ→Correction, ∃hu : ∀n, Core (u n),
      Tendsto (fun n=>(coreElement nu (u n) (hu n),staticCoreOutput d hs nu (u n) (hu n)))
        atTop (𝓝 (X,f)) := by
  classical
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp h
  choose u hu he using hz
  refine ⟨u,hu,?_⟩
  have heq : z=(fun n=>(coreElement nu (u n) (hu n),staticCoreOutput d hs nu (u n) (hu n))) :=
    funext he
  rwa [heq] at ht

theorem graph_fiber_identity (d : Data) (hs : ScalarSmooth d) (nu : ℝ)
    (X : EnergyCarrier nu) (f : OutputL2) (h : (X,f)∈closedGraph d hs nu) :
    (fun p=>f p)=ᵐ[halfSpaceMeasure] (fun p=>staticFiber d nu p (X.val p)) := by
  obtain ⟨u,hu,ht⟩ := graph_sequence d hs nu X f h
  have hx0 : Tendsto (fun n=>coreElement nu (u n) (hu n)) atTop (𝓝 X) :=
    continuous_fst.continuousAt.tendsto.comp ht
  have hf0 : Tendsto (fun n=>staticCoreOutput d hs nu (u n) (hu n)) atTop (𝓝 f) :=
    continuous_snd.continuousAt.tendsto.comp ht
  have hx := (carrierInclusion nu).continuous.continuousAt.tendsto.comp hx0
  exact static_graph_limit d hs nu u hu X.val f hx hf0

/-- The closed relation is single-valued; its domain is not asserted to be
all of the energy carrier. -/
theorem graph_single_valued (d : Data) (hs : ScalarSmooth d) (nu : ℝ)
    (X : EnergyCarrier nu) (f g : OutputL2)
    (hf : (X,f)∈closedGraph d hs nu) (hg : (X,g)∈closedGraph d hs nu) : f=g := by
  apply Lp.ext
  exact (graph_fiber_identity d hs nu X f hf).trans (graph_fiber_identity d hs nu X g hg).symm

end KWA3StaticGraph
