import Input2HpairExtend502Consumer
import Input2HpairRequiredZero1507
import Input2HpairBoundary1507
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Input2HpairAdmissionConsumer1507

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
  exact Input2HpairExtend502Consumer.hpair_of_separated A B μ v hI

end Input2HpairAdmissionConsumer1507
