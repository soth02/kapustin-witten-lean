import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false

open scoped InnerProductSpace

namespace Input2Green412

theorem green_pointwise {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A B A' : ℝ → F →L[ℝ] F) (v v' : ℝ → F) (b : ℝ)
    (hAd : HasDerivAt A (A' b) b) (hvd : HasDerivAt v (v' b) b)
    (hA : ∀ x y : F, ⟪A b x, y⟫_ℂ = -⟪x, A b y⟫_ℂ)
    (hB : ∀ x : F, ⟪B b x, x⟫_ℂ - ⟪x, B b x⟫_ℂ = -⟪x, A' b x⟫_ℂ) :
    HasDerivAt (fun t => ⟪v t, A t (v t)⟫_ℂ)
      (-(⟪A b (v' b) + B b (v b), v b⟫_ℂ - ⟪v b, A b (v' b) + B b (v b)⟫_ℂ)) b := by
  have hd := hvd.inner Complex (hAd.clm_apply hvd)
  convert hd using 1
  simp only [inner_add_left, inner_add_right]
  rw [hA (v' b) (v b)]
  have hb := hB (v b)
  linear_combination -hb


end Input2Green412

