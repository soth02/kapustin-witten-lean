import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Topology.Algebra.Module.LinearPMap

namespace Input2AngularGraphCoreClifford219

theorem full_domain_clifford_of_graph_core
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (B : LinearPMap ℂ H H) (hB : B.IsClosed)
    (C : Submodule ℂ H) (hC : C ≤ B.domain)
    (hcore : (B.domRestrict C).graph.topologicalClosure = B.graph)
    (Γ : H →L[ℂ] H)
    (hΓsq : ∀ x : H, Γ (Γ x) = -x)
    (hΓC : ∀ x : H, x ∈ C → Γ x ∈ C)
    (hanti : ∀ x : C,
      B ⟨Γ (x : H), hC (hΓC (x : H) x.property)⟩ =
        -(Γ (B ⟨(x : H), hC x.property⟩))) :
    (∀ x : B.domain, (Γ (x : H), -(Γ (B x))) ∈ B.graph) ∧
      Γ '' (B.domain : Set H) = (B.domain : Set H) := by
  -- Φ (x, y) = (Γ x, -Γ y), a continuous linear map on H × H.
  let Φ : (H × H) →L[ℂ] (H × H) := Γ.prodMap (-Γ)
  have hΦ : ∀ p : H × H, Φ p = (Γ p.1, -(Γ p.2)) := fun _ => rfl
  -- S = Φ⁻¹(graph B) is a closed submodule.
  let S : Submodule ℂ (H × H) := B.graph.comap (Φ : (H × H) →ₗ[ℂ] (H × H))
  have hBc : _root_.IsClosed (B.graph : Set (H × H)) := hB
  have hS : _root_.IsClosed (S : Set (H × H)) := hBc.preimage Φ.continuous
  -- The restricted core graph lies in S: this uses only hC, hΓC, hanti.
  have hcoreS : (B.domRestrict C).graph ≤ S := by
    rintro ⟨a, b⟩ h
    rw [LinearPMap.mem_graph_iff] at h
    obtain ⟨y, hya, hyb⟩ := h
    simp only at hya hyb
    have hyC : (y : H) ∈ C := (Submodule.mem_inf.1 y.2).1
    have hval : (B.domRestrict C) y = B ⟨(y : H), hC hyC⟩ :=
      LinearPMap.domRestrict_apply rfl
    show Φ (a, b) ∈ B.graph
    rw [hΦ, LinearPMap.mem_graph_iff]
    refine ⟨⟨Γ (y : H), hC (hΓC (y : H) hyC)⟩, ?_, ?_⟩
    · show Γ (y : H) = Γ a
      rw [hya]
    · have h1 := hanti ⟨(y : H), hyC⟩
      show B ⟨Γ (y : H), hC (hΓC (y : H) hyC)⟩ = -(Γ b)
      rw [h1, ← hyb, hval]
  -- Closure minimality and the graph-core hypothesis give graph B ≤ S.
  have hgraphS : B.graph ≤ S := by
    rw [← hcore]
    exact Submodule.topologicalClosure_minimal _ hcoreS hS
  have hact : ∀ x : B.domain, (Γ (x : H), -(Γ (B x))) ∈ B.graph := by
    intro x
    have hx : ((x : H), B x) ∈ S := hgraphS (LinearPMap.mem_graph B x)
    have hx' : Φ ((x : H), B x) ∈ B.graph := hx
    rwa [hΦ] at hx'
  refine ⟨hact, ?_⟩
  -- Domain equality: forward inclusion from hact, reverse from Γ² = -I.
  have hmem : ∀ x : H, x ∈ B.domain → Γ x ∈ B.domain := fun x hx =>
    LinearPMap.mem_domain_of_mem_graph (hact ⟨x, hx⟩)
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hmem x hx
  · intro y hy
    refine ⟨-(Γ y), ?_, ?_⟩
    · exact B.domain.neg_mem (hmem y hy)
    · rw [map_neg, hΓsq, neg_neg]

end Input2AngularGraphCoreClifford219
