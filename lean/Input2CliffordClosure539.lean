import Input2AngularGraphCoreClifford219

set_option autoImplicit false

namespace Input2CliffordClosure539

open LinearPMap

/-- The closure of any `LinearPMap`, restricted back to the original domain, is the original map.
(This is the equality inside the proof of Mathlib's `LinearPMap.closureHasCore`.) -/
theorem closure_domRestrict_domain {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : H →ₗ.[ℂ] H) : f.closure.domRestrict f.domain = f := by
  ext x h1 h2
  · simp only [domRestrict_domain, Submodule.mem_inf, and_iff_left_iff_imp]
    intro hx
    exact f.le_closure.1 hx
  let z : f.closure.domain := ⟨x, f.le_closure.1 h2⟩
  have hyz : x = z := rfl
  rw [f.le_closure.2 hyz]
  exact domRestrict_apply hyz

/-- Graph-core identity: the domain of a closable `f` is a graph core of `f.closure`. -/
theorem graph_core_of_closable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : H →ₗ.[ℂ] H) (hf : f.IsClosable) :
    (f.closure.domRestrict f.domain).graph.topologicalClosure = f.closure.graph := by
  rw [closure_domRestrict_domain f]
  exact hf.graph_closure_eq_closure_graph

/-- Generic form: a `Γ`-anticommuting closable operator has a `Γ`-anticommuting closure. -/
theorem clifford_closure_of_closable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (T : H →ₗ.[ℂ] H) (hT : T.IsClosable)
    (Γ : H →L[ℂ] H) (hΓsq : ∀ x : H, Γ (Γ x) = -x)
    (hGC : ∀ u : T.domain, Γ (u : H) ∈ T.domain)
    (hGB : ∀ u : T.domain, T ⟨Γ (u : H), hGC u⟩ = -Γ (T u)) :
    ∃ hΓdom : ∀ v : T.closure.domain, Γ (v : H) ∈ T.closure.domain,
      ∀ v : T.closure.domain, T.closure ⟨Γ (v : H), hΓdom v⟩ = -Γ (T.closure v) := by
  have hC : T.domain ≤ T.closure.domain := T.le_closure.1
  have hΓC : ∀ x : H, x ∈ T.domain → Γ x ∈ T.domain := fun x hx => hGC ⟨x, hx⟩
  have hanti : ∀ x : T.domain,
      T.closure ⟨Γ (x : H), hC (hΓC (x : H) x.property)⟩ =
        -(Γ (T.closure ⟨(x : H), hC x.property⟩)) := by
    intro x
    have h1 : T ⟨Γ (x : H), hGC x⟩ = T.closure ⟨Γ (x : H), hC (hΓC (x : H) x.property)⟩ :=
      T.le_closure.2 rfl
    have h2 : T x = T.closure ⟨(x : H), hC x.property⟩ := T.le_closure.2 rfl
    rw [← h1, ← h2]
    exact hGB x
  obtain ⟨hmem, -⟩ :=
    Input2AngularGraphCoreClifford219.full_domain_clifford_of_graph_core T.closure
      hT.closure_isClosed T.domain hC (graph_core_of_closable T hT) Γ hΓsq hΓC hanti
  refine ⟨fun v => mem_domain_of_mem_graph (hmem v), fun v => ?_⟩
  obtain ⟨y, hy1, hy2⟩ := (mem_graph_iff _).1 (hmem v)
  have hy : y = ⟨Γ (v : H), mem_domain_of_mem_graph (hmem v)⟩ := Subtype.ext hy1
  rw [← hy]
  exact hy2

theorem clifford_closure {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (C : Submodule ℂ H) (B : C →ₗ[ℂ] C)
    (hT : ({ domain := C, toFun := C.subtype ∘ₗ B } : H →ₗ.[ℂ] H).IsClosable)
    (Γ : H →L[ℂ] H) (hΓsq : ∀ x : H, Γ (Γ x) = -x)
    (hGC : ∀ u : C, Γ (u : H) ∈ C)
    (hGB : ∀ u : C, (B ⟨Γ (u : H), hGC u⟩ : H) = -Γ (B u)) :
    ∃ hΓdom : ∀ v : ({ domain := C, toFun := C.subtype ∘ₗ B } : H →ₗ.[ℂ] H).closure.domain,
        Γ (v : H) ∈ ({ domain := C, toFun := C.subtype ∘ₗ B } : H →ₗ.[ℂ] H).closure.domain,
      ∀ v : ({ domain := C, toFun := C.subtype ∘ₗ B } : H →ₗ.[ℂ] H).closure.domain,
        ({ domain := C, toFun := C.subtype ∘ₗ B } : H →ₗ.[ℂ] H).closure ⟨Γ (v : H), hΓdom v⟩ =
          -Γ (({ domain := C, toFun := C.subtype ∘ₗ B } : H →ₗ.[ℂ] H).closure v) :=
  clifford_closure_of_closable _ hT Γ hΓsq hGC hGB

end Input2CliffordClosure539
