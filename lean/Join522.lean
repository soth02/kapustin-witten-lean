import Jets522
import Local522
set_option autoImplicit false
noncomputable section
namespace KWSmooth522
open KWCoordinateLaplacian Set Filter
open scoped ContDiff Topology

theorem approximation_of_localization (hloc : CompactLocalization) : KWMollify512.C2Approximation := by
  intro U K v hU hK hKU hv eta he
  obtain ⟨g, hgc, hgd, V, hV, hKV, hgv⟩ := hloc U K v hU hK hKU hv
  obtain ⟨w, hws, hw⟩ := global_c2_approximation g hgd hgc K hK eta he
  refine ⟨w, hws, ?_⟩
  intro x hx j hj
  have hh : g =ᶠ[𝓝 x] v := Filter.eventually_of_mem (hV.mem_nhds (hKV hx)) hgv
  rw [← jets_eq_of_germ g v x hh j]
  exact hw x hx j hj

theorem c2Approximation : KWMollify512.C2Approximation :=
  approximation_of_localization compact_localization

theorem target_identity : KWMollify512.C2Approximation ↔
  (∀ (U K : Set Point) (v : Point → ℝ), IsOpen U → IsCompact K → K ⊆ U →
    ContDiffOn ℝ 2 v U → ∀ eta : ℝ, 0 < eta →
    ∃ w : Point → ℝ, ContDiff ℝ ∞ w ∧ ∀ x ∈ K, ∀ j : ℕ, j ≤ 2 →
      ‖iteratedFDeriv ℝ j w x - iteratedFDeriv ℝ j v x‖ ≤ eta) := Iff.rfl
end KWSmooth522
