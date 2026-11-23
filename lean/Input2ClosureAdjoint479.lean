import Input2AdjointGraph479

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace

namespace Input2ClosureAdjoint479

theorem closure_adjoint_eq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →ₗ.[ℂ] H) (hT : Dense (T.domain : Set H))
    (hTc : T.IsClosable) :
    T.closure.adjoint = T.adjoint := by
  have hTd' : Dense (T.closure.domain : Set H) := hT.mono (LinearPMap.le_closure T).1
  apply LinearPMap.eq_of_eq_graph
  apply SetLike.coe_injective
  rw [Input2AdjointGraph479.adjoint_graph_eq T.closure hTd',
    Input2AdjointGraph479.adjoint_graph_eq T hT]
  ext p
  simp only [Set.mem_iInter, Set.mem_setOf_eq]
  constructor
  · intro hp x
    have hg := LinearPMap.le_graph_of_le (LinearPMap.le_closure T)
      (LinearPMap.mem_graph T x)
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).mp hg
    simpa only [hy1, hy2] using hp y
  · intro hp x
    let G : Set (H × H) := {q | ⟪p.2, q.1⟫_ℂ = ⟪p.1, q.2⟫_ℂ}
    have hG : IsClosed G := isClosed_eq
      (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
    have hsub : (T.graph : Set (H × H)) ⊆ G := by
      intro q hq
      obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).mp hq
      change ⟪p.2, q.1⟫_ℂ = ⟪p.1, q.2⟫_ℂ
      rw [← hy1, ← hy2]
      exact hp y
    have hcl : closure (T.graph : Set (H × H)) ⊆ G := closure_minimal hsub hG
    rw [← Submodule.topologicalClosure_coe, hTc.graph_closure_eq_closure_graph] at hcl
    exact hcl (LinearPMap.mem_graph T.closure x)

end Input2ClosureAdjoint479
