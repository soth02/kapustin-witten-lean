import GreenPointwise1435
import GreenIntegrated1435

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace

namespace Input2GreenDefect418

theorem green_defect_identity {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {a c : ℝ} (A B A' : ℝ → F →L[ℝ] F) (v v' : ℝ → F) (μ : ℂ)
    (hAd : ∀ b ∈ Set.Ioo a c, HasDerivAt A (A' b) b)
    (hvd : ∀ b ∈ Set.Ioo a c, HasDerivAt v (v' b) b)
    (hA : ∀ b ∈ Set.Ioo a c, ∀ x y : F, ⟪A b x, y⟫_ℂ = -⟪x, A b y⟫_ℂ)
    (hB : ∀ b ∈ Set.Ioo a c, ∀ x : F, ⟪B b x, x⟫_ℂ - ⟪x, B b x⟫_ℂ = -⟪x, A' b x⟫_ℂ)
    (heq : ∀ b ∈ Set.Ioo a c, A b (v' b) + B b (v b) = μ • v b)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Set.Ioo a c) :
    ∫ t, ((χ t : ℝ) : ℂ) * ((starRingEnd ℂ μ - μ) * ⟪v t, v t⟫_ℂ) =
      ∫ t, ((deriv χ t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ := by
  apply Input2Green412.green_integrated
    (fun t => ⟪v t, A t (v t)⟫_ℂ)
    (fun t => (starRingEnd ℂ μ - μ) * ⟪v t, v t⟫_ℂ)
    _ _ χ hχ hχc hχs
  · intro t ht
    have h := Input2Green412.green_pointwise A B A' v v' t
      (hAd t ht) (hvd t ht) (hA t ht) (hB t ht)
    rw [heq t ht, inner_smul_left, inner_smul_right] at h
    convert h using 1 <;> ring
  · intro t ht
    exact (continuousAt_const.mul
      ((hvd t ht).continuousAt.inner (hvd t ht).continuousAt)).continuousWithinAt


end Input2GreenDefect418
