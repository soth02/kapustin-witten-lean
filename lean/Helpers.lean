import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Notation

set_option autoImplicit false
open scoped Matrix InnerProductSpace BigOperators
namespace Input2L4Id604
abbrev E := EuclideanSpace ℂ (Fin 4)
noncomputable def act (M : Matrix (Fin 4) (Fin 4) ℝ) (z : E) : E :=
  (WithLp.equiv 2 (Fin 4 → ℂ)).symm (fun i => ∑ j, (M i j : ℂ) * z j)

theorem adjoint (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : E) :
    ⟪act M u, v⟫_ℂ = ⟪u, act Mᵀ v⟫_ℂ := by
  simp only [PiLp.inner_apply, act, WithLp.equiv_symm_pi_apply,
    RCLike.inner_apply, map_sum, map_mul, Complex.conj_ofReal,
    Finset.sum_mul, Finset.mul_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  congr 1
  funext j
  congr 1
  funext i
  ring

theorem compose (M N : Matrix (Fin 4) (Fin 4) ℝ) (z : E) :
    act M (act N z) = act (M * N) z := by
  apply PiLp.ext
  intro i
  simp only [act, WithLp.equiv_symm_pi_apply, Matrix.mul_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext j
  congr 1
  funext k
  ring

theorem act_add (M N : Matrix (Fin 4) (Fin 4) ℝ) (z : E) :
    act (M + N) z = act M z + act N z := by
  apply PiLp.ext
  intro i
  simp [act, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
end Input2L4Id604

