import Helpers
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Notation

set_option autoImplicit false

open scoped Matrix InnerProductSpace BigOperators

namespace Input2L4Id604

theorem l4_hid (A V S T P Q Q' : Matrix (Fin 4) (Fin 4) ℝ)
    (h1 : Aᵀ * A = Sᵀ * S) (h2 : Aᵀ * V = Sᵀ * T + Q) (h3 : Vᵀ * V = Tᵀ * T + P + Q')
    (x y : EuclideanSpace ℂ (Fin 4)) :
    ‖((WithLp.equiv 2 (Fin 4 → ℂ)).symm (fun i => ∑ j : Fin 4, ((A i j : ℝ) : ℂ) * y j) :
          EuclideanSpace ℂ (Fin 4)) +
        ((WithLp.equiv 2 (Fin 4 → ℂ)).symm (fun i => ∑ j : Fin 4, ((V i j : ℝ) : ℂ) * x j) :
          EuclideanSpace ℂ (Fin 4))‖ ^ 2 =
      ‖((WithLp.equiv 2 (Fin 4 → ℂ)).symm (fun i => ∑ j : Fin 4, ((S i j : ℝ) : ℂ) * y j) :
            EuclideanSpace ℂ (Fin 4)) +
          ((WithLp.equiv 2 (Fin 4 → ℂ)).symm (fun i => ∑ j : Fin 4, ((T i j : ℝ) : ℂ) * x j) :
            EuclideanSpace ℂ (Fin 4))‖ ^ 2 +
        (⟪x, (WithLp.equiv 2 (Fin 4 → ℂ)).symm
          (fun i => ∑ j : Fin 4, ((P i j : ℝ) : ℂ) * x j)⟫_ℂ).re +
        2 * (⟪y, (WithLp.equiv 2 (Fin 4 → ℂ)).symm
          (fun i => ∑ j : Fin 4, ((Q i j : ℝ) : ℂ) * x j)⟫_ℂ).re +
        (⟪x, (WithLp.equiv 2 (Fin 4 → ℂ)).symm
          (fun i => ∑ j : Fin 4, ((Q' i j : ℝ) : ℂ) * x j)⟫_ℂ).re := by
  change ‖act A y + act V x‖ ^ 2 = ‖act S y + act T x‖ ^ 2 +
    (⟪x, act P x⟫_ℂ).re + 2 * (⟪y, act Q x⟫_ℂ).re + (⟪x, act Q' x⟫_ℂ).re
  have self (M : Matrix (Fin 4) (Fin 4) ℝ) (z : E) :
      ‖act M z‖ ^ 2 = (⟪z, act (Mᵀ * M) z⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), adjoint, compose]
    rfl
  rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ),
    self, self, self, self, adjoint, compose, adjoint, compose, h1, h2, h3,
    act_add, act_add, act_add, inner_add_right, inner_add_right, inner_add_right]
  change _ + 2 * (⟪y, act (Sᵀ * T) x⟫_ℂ + ⟪y, act Q x⟫_ℂ).re + _ =
    _ + 2 * (⟪y, act (Sᵀ * T) x⟫_ℂ).re + _ + _ +
      2 * (⟪y, act Q x⟫_ℂ).re + _
  simp only [Complex.add_re]
  ring


end Input2L4Id604
