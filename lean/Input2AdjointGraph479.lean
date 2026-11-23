import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Topology.Algebra.Module.LinearPMap
import CirclePairing1416

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped InnerProductSpace

namespace Input2AdjointGraph479

theorem adjoint_graph_eq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →ₗ.[ℂ] H) (hT : Dense (T.domain : Set H)) :
    (T.adjoint.graph : Set (H × H)) =
      ⋂ x : T.domain, {p : H × H | ⟪p.2, (x : H)⟫_ℂ = ⟪p.1, T x⟫_ℂ} := by
  ext p
  simp only [Set.mem_iInter, Set.mem_setOf_eq]
  constructor
  · intro hp
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).mp hp
    intro x
    rw [← hy1, ← hy2]
    exact LinearPMap.adjoint_isFormalAdjoint hT y x
  · intro hp
    have hm := LinearPMap.mem_adjoint_domain_of_exists p.1 ⟨p.2, hp⟩
    exact (LinearPMap.mem_graph_iff _).mpr
      ⟨⟨p.1, hm⟩, rfl, LinearPMap.adjoint_apply_eq hT ⟨p.1, hm⟩ hp⟩

theorem adjoint_isClosed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →ₗ.[ℂ] H) (hT : Dense (T.domain : Set H)) :
    T.adjoint.IsClosed := by
  unfold LinearPMap.IsClosed
  rw [adjoint_graph_eq T hT]
  exact isClosed_iInter fun x => isClosed_eq
    (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)

theorem pairing_iff_adjoint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (C : Submodule ℂ H) (hC : Dense (C : Set H)) (B : C →ₗ[ℂ] C)
    (x y : H) :
    CirclePairing1416.Pairing C B x y ↔
      ∃ hx : x ∈ (⟨C, C.subtype ∘ₗ B⟩ : H →ₗ.[ℂ] H).adjoint.domain,
        (⟨C, C.subtype ∘ₗ B⟩ : H →ₗ.[ℂ] H).adjoint ⟨x, hx⟩ = y := by
  let T : H →ₗ.[ℂ] H := ⟨C, C.subtype ∘ₗ B⟩
  constructor
  · intro h
    have hp : ∀ u : T.domain, ⟪y, (u : H)⟫_ℂ = ⟪x, T u⟫_ℂ := by
      intro u
      rw [← inner_conj_symm, ← inner_conj_symm x]
      exact congrArg (starRingEnd ℂ) (h u).symm
    have hm := LinearPMap.mem_adjoint_domain_of_exists x ⟨y, hp⟩
    exact ⟨hm, LinearPMap.adjoint_apply_eq hC ⟨x, hm⟩ hp⟩
  · rintro ⟨hx, hxy⟩ u
    have hp := LinearPMap.adjoint_isFormalAdjoint (T := T) hC ⟨x, hx⟩ u
    rw [hxy] at hp
    rw [← inner_conj_symm, ← inner_conj_symm (u : H)]
    exact congrArg (starRingEnd ℂ) hp.symm

end Input2AdjointGraph479
