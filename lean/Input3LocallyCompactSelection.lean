import Input3OriginalFullInverse
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompleteSeparated

open Set Filter Metric Topology
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3FiniteForcing

theorem locally_uniform_subsequence {X E : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SigmaCompactSpace X] [NormedAddCommGroup E] [ProperSpace E]
    (a : ℕ → C(X,E)) (he : Equicontinuous (fun n x => a n x))
    (M : ℝ) (hM : ∀ n x, ‖a n x‖≤M) :
    ∃ b : C(X,E), ∃ σ : ℕ → ℕ, StrictMono σ ∧ TendstoLocallyUniformly (fun n x => a (σ n) x) b atTop := by
  classical
  let S := Set.range a
  have eqr : Equicontinuous (fun (i:S) x => i.val x) := by
    let idx (i : S) := Classical.choose i.property
    have hh := he.comp idx
    have e : (fun (i:S) x => i.val x) = (fun n x => a n x) ∘ idx := by
      funext i x
      exact (congrArg (fun f : C(X,E) => f x) (Classical.choose_spec i.property)).symm
    exact e ▸ hh
  letI : T2Space (UniformOnFun X E {K : Set X | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr
      (fun x => mem_sUnion_of_mem (mem_singleton x) isCompact_singleton))
  have hh : IsCompact (closure S) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := fun (g : C(X,E)) x => g x)
      (fun _ (h : IsCompact _) => h) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K _
      exact eqr.equicontinuousOn K
    · intro K hK x hx
      refine ⟨closedBall 0 M,isCompact_closedBall _ _,?_⟩
      rintro _ ⟨n,rfl⟩
      simpa only [mem_closedBall,dist_zero_right] using hM n x
  obtain ⟨b,_,σ,hσ,ht⟩ := hh.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨b,σ,hσ,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht⟩

end Input3FiniteForcing
