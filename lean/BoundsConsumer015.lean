/-
Branch zero-profile-bounds-lean-015 — THE CONSUMER.

`KWBounds015.actual_zero_profile_bounds015` is the literal frozen Z0-BOUNDS-Lean
signature: only `q : Pair084`, `PairCore084 q`, `0 < r` and `Mode084 0 q r` are
assumed, and FOUR COMMON witnesses `δ, hpole, C, M` serve all 48 actual raw
coordinates and all seven clauses at once.

No smoothness, collar, bound, pole-zero, integrability or energy-sign premise is
supplied to the theorem; every clause is derived from the accepted 070/086/092 seams.
-/
import ActualPole015
import ThreeIntegrals015

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace KWBounds015

open Set
open KWInteger084
open MeasureTheory

/-- **Z0-BOUNDS-Lean.**  The actual zero-mode bounded-pole profile class. -/
theorem actual_zero_profile_bounds015
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    ∃ δ hpole C M : ℝ,
      0 < δ ∧ δ < hpole ∧ hpole < 1 ∧ 0 ≤ C ∧ 0 ≤ M ∧
      ∀ k : Sum (Fin 24) (Fin 24),
        let F := KWBounds015.profile015 q r k
        ContDiffOn ℝ (⊤ : ℕ∞) F (Set.Ioo 0 1) ∧
        (∀ h ∈ Set.Ioo 0 δ, F h = 0 ∧ deriv F h = 0) ∧
        (∀ h ∈ Set.Ico hpole 1, |F h| ≤ M) ∧
        (∀ h ∈ Set.Ico hpole 1, Real.sqrt (1 - h^2) * |deriv F h| ≤ C) ∧
        MeasureTheory.IntegrableOn (fun h => (F h)^2) (Set.Ioo 0 1) MeasureTheory.volume ∧
        MeasureTheory.IntegrableOn (fun h => (1-h^2)*(deriv F h)^2)
          (Set.Ioo 0 1) MeasureTheory.volume ∧
        MeasureTheory.IntegrableOn (fun h => (1-h^2)*(deriv F h-F h/h)^2)
          (Set.Ioo 0 1) MeasureTheory.volume := by
  obtain ⟨δ, hpole, C, M, hδ0, hδp, hp1, hC, hM, hcol, hB, hW⟩ :=
    actual_pole_bounds015 q hq r hr
  refine ⟨δ, hpole, C, M, hδ0, hδp, hp1, hC, hM, ?_⟩
  intro k
  dsimp only
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (profile015 q r k) (Ioo (0:ℝ) 1) :=
    actual_smooth015 q hq r k
  have hreg : ContDiffOn ℝ 1 (profile015 q r k) (Ioo (0:ℝ) 1) :=
    hsmooth.of_le (by exact_mod_cast le_top)
  obtain ⟨hI1, hI2, hI3⟩ :=
    KWThree015.generic_three015 hδ0 hδp hp1 hC hM hreg (hcol k) (hB k) (hW k)
  exact ⟨hsmooth, hcol k, hB k, hW k, hI1, hI2, hI3⟩

/-- Consumer projection: the 24 ACTUAL REAL meridian coordinates. -/
theorem real_bounds015
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    ∃ δ hpole C M : ℝ,
      0 < δ ∧ δ < hpole ∧ hpole < 1 ∧ 0 ≤ C ∧ 0 ≤ M ∧
      ∀ j : Fin 24,
        let F := fun h : ℝ => KWData086.uMer086 q r h j
        ContDiffOn ℝ (⊤ : ℕ∞) F (Set.Ioo 0 1) ∧
        (∀ h ∈ Set.Ioo 0 δ, F h = 0 ∧ deriv F h = 0) ∧
        (∀ h ∈ Set.Ico hpole 1, |F h| ≤ M) ∧
        (∀ h ∈ Set.Ico hpole 1, Real.sqrt (1 - h^2) * |deriv F h| ≤ C) ∧
        MeasureTheory.IntegrableOn (fun h => (F h)^2) (Set.Ioo 0 1) MeasureTheory.volume ∧
        MeasureTheory.IntegrableOn (fun h => (1-h^2)*(deriv F h)^2)
          (Set.Ioo 0 1) MeasureTheory.volume ∧
        MeasureTheory.IntegrableOn (fun h => (1-h^2)*(deriv F h-F h/h)^2)
          (Set.Ioo 0 1) MeasureTheory.volume := by
  obtain ⟨δ, hpole, C, M, h1, h2, h3, h4, h5, hall⟩ :=
    actual_zero_profile_bounds015 q hq r hr hm
  exact ⟨δ, hpole, C, M, h1, h2, h3, h4, h5, fun j => hall (Sum.inl j)⟩

/-- Consumer projection: the 24 ACTUAL IMAGINARY meridian coordinates. -/
theorem imag_bounds015
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    ∃ δ hpole C M : ℝ,
      0 < δ ∧ δ < hpole ∧ hpole < 1 ∧ 0 ≤ C ∧ 0 ≤ M ∧
      ∀ j : Fin 24,
        let F := fun h : ℝ => KWData086.vMer086 q r h j
        ContDiffOn ℝ (⊤ : ℕ∞) F (Set.Ioo 0 1) ∧
        (∀ h ∈ Set.Ioo 0 δ, F h = 0 ∧ deriv F h = 0) ∧
        (∀ h ∈ Set.Ico hpole 1, |F h| ≤ M) ∧
        (∀ h ∈ Set.Ico hpole 1, Real.sqrt (1 - h^2) * |deriv F h| ≤ C) ∧
        MeasureTheory.IntegrableOn (fun h => (F h)^2) (Set.Ioo 0 1) MeasureTheory.volume ∧
        MeasureTheory.IntegrableOn (fun h => (1-h^2)*(deriv F h)^2)
          (Set.Ioo 0 1) MeasureTheory.volume ∧
        MeasureTheory.IntegrableOn (fun h => (1-h^2)*(deriv F h-F h/h)^2)
          (Set.Ioo 0 1) MeasureTheory.volume := by
  obtain ⟨δ, hpole, C, M, h1, h2, h3, h4, h5, hall⟩ :=
    actual_zero_profile_bounds015 q hq r hr hm
  exact ⟨δ, hpole, C, M, h1, h2, h3, h4, h5, fun j => hall (Sum.inr j)⟩

#print axioms actual_zero_profile_bounds015
#print axioms real_bounds015
#print axioms imag_bounds015

end KWBounds015
