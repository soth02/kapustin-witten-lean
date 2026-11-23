import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped InnerProductSpace BigOperators

namespace Input2L4Cplx604

theorem scalar_re (a b : ℂ) (m : ℝ) :
    (star a * ((m : ℂ) * b)).re = m * (a.re * b.re + a.im * b.im) := by
  change (starRingEnd ℂ a * ((m : ℂ) * b)).re = _
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, zero_add, Complex.conj_re, Complex.conj_im]
  ring

theorem re_inner_real_matrix (M : Fin 4 → Fin 4 → ℝ) (y x : EuclideanSpace ℂ (Fin 4)) :
    (⟪y, (WithLp.equiv 2 (Fin 4 → ℂ)).symm
        (fun i => ∑ j : Fin 4, ((M i j : ℝ) : ℂ) * x j)⟫_ℂ).re =
      ∑ i : Fin 4, ∑ j : Fin 4, M i j * ((y i).re * (x j).re + (y i).im * (x j).im) := by
  simp only [PiLp.inner_apply, WithLp.equiv_symm_pi_apply, RCLike.inner_apply,
    Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  exact scalar_re (y i) (x j) (M i j)

theorem norm_sq_re_im (x : EuclideanSpace ℂ (Fin 4)) :
    ‖x‖ ^ 2 = ∑ i : Fin 4, ((x i).re ^ 2 + (x i).im ^ 2) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg ‖x i‖))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

end Input2L4Cplx604
