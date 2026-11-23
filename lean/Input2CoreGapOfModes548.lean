import CirclePairing1416
import Input2CircleParsevalSum542
import Input2CoreProjectCommute543

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace

namespace Input2CoreGapOfModes548

/-- S1+S2 assembly (contract 553). For `u ∈ C0`, the normalized projections
`c • project U k u` (`c = (2π)⁻¹`) lie in `C0` (hmem0, `smul_mem`) and are of type `k`
(1416 `project_equivariant`), and `B` maps them to `c • project U k (B u)`
(1578 `core_project_commute`). The per-mode bound (hmode) squared, summed with 1582
`circle_parseval` at `u` and at `B u` (`hasSum_le`), gives `β² ‖u‖² ≤ ‖B u‖²`. -/
theorem core_gap_of_modes {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (U : ℝ → H →L[ℂ] H) (hc : ∀ x : H, Continuous (fun s : ℝ => U s x))
    (hper : ∀ s : ℝ, U (s + 2 * Real.pi) = U s)
    (hadd : ∀ (s t : ℝ) (x : H), U (s + t) x = U s (U t x))
    (hzero : U 0 = ContinuousLinearMap.id ℂ H)
    (hiso : ∀ (s : ℝ) (x : H), ‖U s x‖ = ‖x‖)
    (C : Submodule ℂ H) (hC : Dense (C : Set H)) (B : C →ₗ[ℂ] C)
    (hBs : ∀ u v : C, ⟪(B u : H), (v : H)⟫_ℂ = ⟪(u : H), (B v : H)⟫_ℂ)
    (hp : ∀ (s : ℝ) (u : H), u ∈ C → U s u ∈ C)
    (hb : ∀ (s : ℝ) (u : C), (B ⟨U s u, hp s u u.property⟩ : H) = U s (B u))
    (C0 : Submodule ℂ H) (hC0 : C0 ≤ C)
    (hmem0 : ∀ (k : ℤ) (u : H), u ∈ C0 → CirclePairing1416.project U k u ∈ C0)
    (β : ℝ) (hβ : 0 ≤ β)
    (hmode : ∀ (k : ℤ) (w : H) (hw : w ∈ C0),
      (∀ t : ℝ, U t w = CirclePairing1416.phase k t • w) →
        β * ‖w‖ ≤ ‖(B ⟨w, hC0 hw⟩ : H)‖)
    (u : H) (hu : u ∈ C0) :
    β * ‖u‖ ≤ ‖(B ⟨u, hC0 hu⟩ : H)‖ := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℂ, c = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  -- the normalized projection of `u` stays in `C0`
  have hPC0 : ∀ k : ℤ, c • CirclePairing1416.project U k u ∈ C0 :=
    fun k => C0.smul_mem c (hmem0 k u hu)
  -- it is of type `k`
  have htype : ∀ (k : ℤ) (t : ℝ), U t (c • CirclePairing1416.project U k u) =
      CirclePairing1416.phase k t • (c • CirclePairing1416.project U k u) := by
    intro k t
    rw [map_smul, CirclePairing1416.project_equivariant U hc hper hadd k t u, smul_comm]
  -- `B` commutes with the normalized projection
  have hcomm : ∀ k : ℤ, (B ⟨c • CirclePairing1416.project U k u, hC0 (hPC0 k)⟩ : H) =
      c • CirclePairing1416.project U k (B ⟨u, hC0 hu⟩ : H) := by
    intro k
    have h1 := Input2CoreProjectCommute543.core_project_commute U hc C hC B hBs hp hb k
      ⟨u, hC0 hu⟩ (hC0 (hmem0 k u hu))
    have h2 : (⟨c • CirclePairing1416.project U k u, hC0 (hPC0 k)⟩ : C) =
        c • (⟨CirclePairing1416.project U k u, hC0 (hmem0 k u hu)⟩ : C) := rfl
    rw [h2, map_smul, Submodule.coe_smul, h1]
  -- the squared per-mode bound
  have hmodek : ∀ k : ℤ, β ^ 2 * ‖c • CirclePairing1416.project U k u‖ ^ 2 ≤
      ‖c • CirclePairing1416.project U k (B ⟨u, hC0 hu⟩ : H)‖ ^ 2 := by
    intro k
    have h := hmode k _ (hPC0 k) (htype k)
    rw [hcomm k] at h
    have h0 : 0 ≤ β * ‖c • CirclePairing1416.project U k u‖ := mul_nonneg hβ (norm_nonneg _)
    calc β ^ 2 * ‖c • CirclePairing1416.project U k u‖ ^ 2
        = (β * ‖c • CirclePairing1416.project U k u‖) ^ 2 := by ring
      _ ≤ ‖c • CirclePairing1416.project U k (B ⟨u, hC0 hu⟩ : H)‖ ^ 2 :=
        pow_le_pow_left₀ h0 h 2
  -- Parseval at `u` and at `B u`
  have hS1 := (Input2CircleParsevalSum542.circle_parseval U hc hper hadd hzero hiso u).mul_left
    (β ^ 2)
  have hS2 := Input2CircleParsevalSum542.circle_parseval U hc hper hadd hzero hiso
    (B ⟨u, hC0 hu⟩ : H)
  rw [← hcdef] at hS1 hS2
  have hsq : (β * ‖u‖) ^ 2 ≤ ‖(B ⟨u, hC0 hu⟩ : H)‖ ^ 2 := by
    rw [mul_pow]
    exact hasSum_le hmodek hS1 hS2
  exact (pow_le_pow_iff_left₀ (mul_nonneg hβ (norm_nonneg u)) (norm_nonneg _)
    (two_ne_zero)).mp hsq

end Input2CoreGapOfModes548
