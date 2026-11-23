import A3StaticGraph
import A3WeakTesting
import Mathlib.Analysis.InnerProductSpace.Projection

/-! Transparent inverse assumptions on actual static core fields.
Written sources: FREDHOLM_REDUCTION_012 §§1--4, COMMON_BEND_DOMAIN_013,
and the weighted conjugation discussion in OPPOSITE_MOTION_CORRECTOR_033.
Those arguments retain their scalar, MW spectral and graph-domain inputs;
this file does NOT prove that they instantiate INV for any d or nu.
The normalized pairing below is in the genuine Euclidean24 OutputL2.
No global bounded forward map on the entire energy carrier is assumed. -/
noncomputable section
namespace KWA3InverseInterface
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA2CoreSobolev KWA3EnergyCarrier KWA3OutputL2 KWA3StaticCore KWA3StaticGraph
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

/-- Named analytic import: positivity, coercivity on the actual core, and
zero L2 annihilator of its actual weighted static outputs. No existence,
completed inverse, regularity or boundary conclusion is a clause. -/
def INV (d:Data) (hs:ScalarSmooth d) (nu C:ℝ) : Prop :=
  0<C ∧
  (∀u:Correction,∀hu:Core u,
    ‖coreElement nu u hu‖≤C*‖staticCoreOutput d hs nu u hu‖) ∧
  (∀f:OutputL2,
    (∀u:Correction,∀hu:Core u,⟪f,staticCoreOutput d hs nu u hu⟫_ℝ=0) → f=0)

def coreOutputRange (d:Data) (hs:ScalarSmooth d) (nu:ℝ) : Submodule ℝ OutputL2 :=
  (coreGraph d hs nu).map (LinearMap.snd ℝ (EnergyCarrier nu) OutputL2)

theorem core_output_mem (d:Data) (hs:ScalarSmooth d) (nu:ℝ)
    (u:Correction) (hu:Core u) : staticCoreOutput d hs nu u hu∈coreOutputRange d hs nu :=
  ⟨(coreElement nu u hu,staticCoreOutput d hs nu u hu),⟨u,hu,rfl⟩,rfl⟩

theorem graph_coercivity (d:Data) (hs:ScalarSmooth d) (nu C:ℝ)
    (hI:INV d hs nu C) (X:EnergyCarrier nu) (f:OutputL2)
    (h:(X,f)∈closedGraph d hs nu) : ‖X‖≤C*‖f‖ := by
  obtain ⟨u,hu,hlim⟩:=graph_sequence d hs nu X f h
  apply le_of_tendsto_of_tendsto
    (continuous_fst.norm.continuousAt.tendsto.comp hlim)
    ((continuous_const.mul continuous_snd.norm).continuousAt.tendsto.comp hlim)
  exact Filter.Eventually.of_forall (fun n=>hI.2.1 (u n) (hu n))

theorem core_output_dense (d:Data) (hs:ScalarSmooth d) (nu C:ℝ)
    (hI:INV d hs nu C) : Dense (coreOutputRange d hs nu : Set OutputL2) := by
  have ho:(coreOutputRange d hs nu)ᗮ=⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    apply hI.2.2 f
    intro u hu
    exact (Submodule.mem_orthogonal' _ _).mp hf _ (core_output_mem d hs nu u hu)
  have hc: (coreOutputRange d hs nu).topologicalClosure=⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr ho
  intro f
  have hf:f∈(coreOutputRange d hs nu).topologicalClosure:=by rw [hc]; trivial
  exact hf

end KWA3InverseInterface
