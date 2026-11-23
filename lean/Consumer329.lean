import CellSubspace329

set_option autoImplicit false
noncomputable section
namespace HRKFiniteRank314
open MeasureTheory Set

/-- The exact fixed range supplied to the subsequent mesh-error construction. -/
theorem rkB_family_range (R : ℝ) (_hR : 0 ≤ R) (N : ℕ) (_hN : 1 ≤ N)
    (f : Lp F 2 (mu R)) (hf : f ∈ KWEnergyRestrict170.rkFamily R) :
    ∃ w : SP → F,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w ∧
      HasCompactSupport w ∧
      tsupport w ⊆ KWEnergyRestrict170.Uset R ∧
      KWEnergyRestrict170.h1EnergyOn (KWEnergyRestrict170.Uset R) w ≤ 1 ∧
      (f : SP → F) =ᵐ[mu R] w ∧
      pnClass R N w ∈ cellSpan R N := by
  obtain ⟨w, hw, hc, hs, he, hrep⟩ := hf
  exact ⟨w, hw, hc, hs, he, hrep, pnClass_mem_cellSpan R N w⟩

theorem rkB_fixed_range (R : ℝ) (N : ℕ) :
    FiniteDimensional ℝ (cellSpan R N) ∧
    Module.finrank ℝ (cellSpan R N) ≤ 24 * N ^ 3 ∧
    ∀ w : SP → F, pnClass R N w ∈ cellSpan R N :=
  ⟨cellSpan_finiteDimensional R N, cellSpan_finrank_le R N,
    pnClass_mem_cellSpan R N⟩

end HRKFiniteRank314
