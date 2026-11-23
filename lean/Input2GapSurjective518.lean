import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection
import Input2AdjointGraph479
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped InnerProductSpace
open Filter Topology
namespace Input2GapSurjective518
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
theorem formal_self_adjoint_of_isSelfAdjoint (B : K →ₗ.[ℂ] K) (hB : IsSelfAdjoint B) :
    ∀ x y : B.domain, ⟪B x, (y : K)⟫_ℂ = ⟪(x : K), B y⟫_ℂ := by
  have h := LinearPMap.adjoint_isFormalAdjoint (T := B) hB.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hB] at h
  exact h

theorem isClosed_of_isSelfAdjoint (B : K →ₗ.[ℂ] K) (hB : IsSelfAdjoint B) : B.IsClosed := by
  have h := Input2AdjointGraph479.adjoint_isClosed B hB.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp hB] at h

theorem range_isClosed_of_gap (B : K →ₗ.[ℂ] K) (hc : B.IsClosed)
    (hgap : ∀ v : B.domain, ‖(v : K)‖ ≤ ‖B v‖) :
    IsClosed (LinearMap.range B.toFun : Set K) := by
  classical
  apply isClosed_of_closure_subset
  intro w hw
  obtain ⟨z, hz, hzw⟩ := mem_closure_iff_seq_limit.mp hw
  choose v hv using hz
  have hvc : CauchySeq (fun n => (v n : K)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hzw.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    simpa only [dist_eq_norm, ← hv m, ← hv n, ← map_sub, Submodule.coe_sub] using hgap (v m - v n)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hvc
  have hp : (x, w) ∈ B.graph := hc.mem_of_tendsto (hx.prodMk_nhds hzw)
    (Eventually.of_forall fun n => by
      change ((v n : K), z n) ∈ B.graph
      rw [← hv n]
      exact B.mem_graph (v n))
  obtain ⟨u, _, hu⟩ := (LinearPMap.mem_graph_iff B).mp hp
  exact ⟨u, hu⟩

theorem range_orthogonal_eq_bot (B : K →ₗ.[ℂ] K) (hB : IsSelfAdjoint B)
    (hgap : ∀ v : B.domain, ‖(v : K)‖ ≤ ‖B v‖) :
    (LinearMap.range B.toFun)ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro w hw
  have hz : ∀ v : B.domain, ⟪(0 : K), (v : K)⟫_ℂ = ⟪w, B v⟫_ℂ := by
    intro v
    simpa only [inner_zero_left] using
      ((LinearMap.range B.toFun).mem_orthogonal' w).mp hw (B v) ⟨v, rfl⟩ |>.symm
  have hm := LinearPMap.mem_adjoint_domain_of_exists w ⟨0, hz⟩
  have ha := LinearPMap.adjoint_apply_eq hB.dense_domain ⟨w, hm⟩ hz
  have key : ∀ f g : K →ₗ.[ℂ] K, f = g → ∀ x : f.domain,
      ∃ hx : (x : K) ∈ g.domain, g ⟨x, hx⟩ = f x := by
    rintro f g rfl x
    exact ⟨x.2, rfl⟩
  obtain ⟨hb, hval⟩ := key _ _ (LinearPMap.isSelfAdjoint_def.mp hB) ⟨w, hm⟩
  have hn := hgap ⟨w, hb⟩
  rw [hval, ha, norm_zero] at hn
  exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg w))

theorem surjective_of_gap (B : K →ₗ.[ℂ] K) (hB : IsSelfAdjoint B)
    (hgap : ∀ v : B.domain, ‖(v : K)‖ ≤ ‖B v‖) :
    ∀ w : K, ∃ v : B.domain, B v = w := by
  let R := LinearMap.range B.toFun
  have hc : IsClosed (R : Set K) := range_isClosed_of_gap B (isClosed_of_isSelfAdjoint B hB) hgap
  letI : CompleteSpace R := hc.completeSpace_coe
  have ht : R = ⊤ := Submodule.orthogonal_eq_bot_iff.mp (range_orthogonal_eq_bot B hB hgap)
  intro w
  have hw : w ∈ R := by rw [ht]; trivial
  exact hw
end Input2GapSurjective518
