import CirclePairing1416

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace

namespace Input2CoreProjectCommute543

/-- S2 commutation (generic). Pairing in the linear second slot (plan review 543):
for `w : C`, `⟪w, B⟨Pu,_⟩⟫ = ⟪Bw, Pu⟫` (hBs) `= ∫ phase(-k) s ⟪Bw, U s u⟫` (innerSL through
the interval integral, integrability from hc) `= ∫ phase(-k) s ⟪w, U s (Bu)⟫` (hBs, hp, hb)
`= ⟪w, P(Bu)⟫`; the difference is orthogonal to the dense `C`, hence zero. -/
theorem core_project_commute {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (U : ℝ → H →L[ℂ] H) (hc : ∀ x : H, Continuous (fun s : ℝ => U s x))
    (C : Submodule ℂ H) (hC : Dense (C : Set H)) (B : C →ₗ[ℂ] C)
    (hBs : ∀ u v : C, ⟪(B u : H), (v : H)⟫_ℂ = ⟪(u : H), (B v : H)⟫_ℂ)
    (hp : ∀ (s : ℝ) (u : H), u ∈ C → U s u ∈ C)
    (hb : ∀ (s : ℝ) (u : C), (B ⟨U s u, hp s u u.property⟩ : H) = U s (B u))
    (k : ℤ) (u : C) (hmem : CirclePairing1416.project U k (u : H) ∈ C) :
    (B ⟨CirclePairing1416.project U k (u : H), hmem⟩ : H) =
      CirclePairing1416.project U k (B u : H) := by
  have key : ∀ w : C, ⟪(w : H), (B ⟨CirclePairing1416.project U k (u : H), hmem⟩ : H)⟫_ℂ =
      ⟪(w : H), CirclePairing1416.project U k (B u : H)⟫_ℂ := by
    intro w
    have hx := (CirclePairing1416.integrand_continuous U hc k (u : H)).intervalIntegrable
      (μ := volume) (a := 0) (b := 2 * Real.pi)
    have hy := (CirclePairing1416.integrand_continuous U hc k (B u : H)).intervalIntegrable
      (μ := volume) (a := 0) (b := 2 * Real.pi)
    rw [← hBs w ⟨CirclePairing1416.project U k (u : H), hmem⟩]
    show ⟪(B w : H), CirclePairing1416.project U k (u : H)⟫_ℂ =
      ⟪(w : H), CirclePairing1416.project U k (B u : H)⟫_ℂ
    unfold CirclePairing1416.project
    change (innerSL ℂ (B w : H))
        (∫ s in (0 : ℝ)..2 * Real.pi, CirclePairing1416.phase (-k) s • U s (u : H)) =
      (innerSL ℂ (w : H))
        (∫ s in (0 : ℝ)..2 * Real.pi, CirclePairing1416.phase (-k) s • U s (B u : H))
    rw [← (innerSL ℂ (B w : H)).intervalIntegral_comp_comm hx,
      ← (innerSL ℂ (w : H)).intervalIntegral_comp_comm hy]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [innerSL_apply, inner_smul_right]
    congr 1
    calc ⟪(B w : H), U s (u : H)⟫_ℂ
        = ⟪(w : H), (B ⟨U s u, hp s u u.property⟩ : H)⟫_ℂ := hBs w ⟨U s u, hp s u u.property⟩
      _ = ⟪(w : H), U s (B u : H)⟫_ℂ := by rw [hb]
  set d : H := (B ⟨CirclePairing1416.project U k (u : H), hmem⟩ : H) -
    CirclePairing1416.project U k (B u : H) with hd
  have hsub : (C : Set H) ⊆ {y : H | ⟪y, d⟫_ℂ = 0} := by
    intro y hy
    simp only [Set.mem_setOf_eq, hd, inner_sub_right]
    exact sub_eq_zero.mpr (key ⟨y, hy⟩)
  have hclosed : IsClosed {y : H | ⟪y, d⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hall : ∀ x : H, ⟪x, d⟫_ℂ = 0 := by
    intro x
    have hcl : closure (C : Set H) ⊆ {y : H | ⟪y, d⟫_ℂ = 0} := hclosed.closure_subset_iff.mpr hsub
    exact hcl (by rw [hC.closure_eq]; exact Set.mem_univ x)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall d))

end Input2CoreProjectCommute543
