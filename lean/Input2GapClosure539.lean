import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace Input2GapClosure539

/-- A lower bound `β ‖v‖ ≤ ‖T v‖` on the domain of a closable partial linear map passes to its
closure.  Proof: the set `{p | β ‖p.1‖ ≤ ‖p.2‖}` is closed and contains `T.graph`, hence contains
its topological closure, which is `T.closure.graph`. -/
theorem gap_closure {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →ₗ.[ℂ] E) (hT : T.IsClosable) (β : ℝ)
    (hgap : ∀ v : T.domain, β * ‖(v : E)‖ ≤ ‖T v‖) :
    ∀ v : T.closure.domain, β * ‖(v : E)‖ ≤ ‖T.closure v‖ := by
  intro v
  have hclosed : IsClosed {p : E × E | β * ‖p.1‖ ≤ ‖p.2‖} :=
    isClosed_le (continuous_const.mul (continuous_norm.comp continuous_fst))
      (continuous_norm.comp continuous_snd)
  have hsub : (T.graph : Set (E × E)) ⊆ {p : E × E | β * ‖p.1‖ ≤ ‖p.2‖} := by
    intro p hp
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hp
    obtain ⟨y, hy1, hy2⟩ := hp
    show β * ‖p.1‖ ≤ ‖p.2‖
    rw [← hy1, ← hy2]
    exact hgap y
  have hcl : (T.graph.topologicalClosure : Set (E × E)) ⊆ {p : E × E | β * ‖p.1‖ ≤ ‖p.2‖} := by
    rw [Submodule.topologicalClosure_coe]
    exact closure_minimal hsub hclosed
  have hmem : ((v : E), T.closure v) ∈ T.graph.topologicalClosure := by
    rw [hT.graph_closure_eq_closure_graph]
    exact T.closure.mem_graph v
  exact hcl hmem

end Input2GapClosure539
