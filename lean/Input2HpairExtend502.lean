import Input2HpairCutoff492
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Input2HpairExtend502

theorem hpair_of_separated
    (A B : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3) →L[ℝ] EuclideanSpace ℂ (Fin 8 × Fin 3))
    (μ : ℂ) (v : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hI : ∀ (ξ τ : ℝ → ℝ) (δ : ℝ), ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ Set.Ioo (0 : ℝ) 1 → 0 < δ → (∀ b ∈ tsupport ξ, δ ≤ 1 - b ^ 2) →
      ContDiff ℝ ∞ τ → (∀ s : ℝ, s ≤ δ / 2 → τ s = 0) → (∀ s : ℝ, δ ≤ s → τ s = 1) →
      ∀ φ : EuclideanSpace ℂ (Fin 8 × Fin 3),
        ∫ b in Set.Ioo (0 : ℝ) 1, ⟪(deriv ξ b) • A b φ + (ξ b) • B b φ, v b⟫_ℂ =
          ∫ b in Set.Ioo (0 : ℝ) 1, ⟪(ξ b) • φ, μ • v b⟫_ℂ) :
    ∀ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ Set.Ioo (0 : ℝ) 1 → ∀ φ : EuclideanSpace ℂ (Fin 8 × Fin 3),
        ∫ b, ⟪(deriv ξ b) • A b φ + (ξ b) • B b φ, v b⟫_ℂ =
          ∫ b, ⟪(ξ b) • φ, μ • v b⟫_ℂ := by
  intro ξ hξ hξc hξs φ
  obtain ⟨δ, hδ, hδξ, hτ, hτ0, hτ1⟩ :=
    Input2HpairCutoff492.cutoff_exists ξ hξ hξc hξs
  have hz : ∀ b, b ∉ Set.Ioo (0 : ℝ) 1 → ξ b = 0 ∧ deriv ξ b = 0 := by
    intro b hb
    have hbs : b ∉ tsupport ξ := fun hs => hb (hξs hs)
    exact ⟨image_eq_zero_of_nmem_tsupport hbs,
      Function.nmem_support.mp (fun hd => hbs (support_deriv_subset hd))⟩
  have hl := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := (volume : Measure ℝ)) (s := Set.Ioo (0 : ℝ) 1)
    (f := fun b => ⟪(deriv ξ b) • A b φ + (ξ b) • B b φ, v b⟫_ℂ)
    (fun b hb => by simp only [(hz b hb).1, (hz b hb).2, zero_smul,
      add_zero, inner_zero_left])
  have hr := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := (volume : Measure ℝ)) (s := Set.Ioo (0 : ℝ) 1)
    (f := fun b => ⟪(ξ b) • φ, μ • v b⟫_ℂ)
    (fun b hb => by simp only [(hz b hb).1, zero_smul, inner_zero_left])
  exact hl.symm.trans ((hI ξ _ δ hξ hξc hξs hδ hδξ hτ hτ0 hτ1 φ).trans hr)


end Input2HpairExtend502
