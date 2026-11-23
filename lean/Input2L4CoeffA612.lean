import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.Ring

set_option autoImplicit false
open scoped Matrix BigOperators
namespace Input2L4CoeffA612

theorem l4_coeff_a
    (k b r s : ℝ) (hb : 0 < b) (hr0 : 0 < r)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2)
    (A V S W Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : A = (!![0, 0, -r, 0;
      0, 0, 0, -r;
      r, 0, 0, 0;
      0, r, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ))
    (hV : V = (!![-k-1, s*r, (k-1)*b/r-r/b, s*r^2/b;
      s*r, -k, s*r^2/b, k*b/r;
      (k-2)*b/r-r/b, s*r^2/b, k, -s*r;
      s*r^2/b, (k-1)*b/r, -s*r, k-1] : Matrix (Fin 4) (Fin 4) ℝ))
    (hS : S = (!![r, 0, 0, 0;
      0, r, 0, 0;
      0, 0, r, 0;
      0, 0, 0, r] : Matrix (Fin 4) (Fin 4) ℝ))
    (hW : W = (!![-r/(2*b), 0, -1/2, 0;
      0, -r/(2*b), 0, -1/2;
      1/2, 0, -r/(2*b), 0;
      0, 1/2, 0, -r/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ))
    (hQ : Q = (!![(k-2)*b-r^2/(2*b), s*r^3/b, r*(k+1/2), -s*r^2;
      s*r^3/b, (k-1)*b+r^2/(2*b), -s*r^2, r*(k-1/2);
      r*(k+1/2), -s*r^2, -(k-1)*b+3*r^2/(2*b), -s*r^3/b;
      -s*r^2, r*(k-1/2), -s*r^3/b, -k*b+r^2/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ))
    : Aᵀ * A = Sᵀ * S ∧ Aᵀ * V = Sᵀ * W + Q := by
  have hr' : r ≠ 0 := ne_of_gt hr0
  -- the only cancellation used: r * (x / r) = x for r ≠ 0 (no b, r^2, s^2 relation is needed)
  have key : ∀ x : ℝ, r * (x / r) = x := fun x => by
    rw [mul_comm]; exact div_mul_cancel₀ x hr'
  subst hA hV hS hW hQ
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, mul_sub, mul_add, key] <;>
      ring

theorem l4_q_symm (k b r s : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hQ : Q = (!![(k-2)*b-r^2/(2*b), s*r^3/b, r*(k+1/2), -s*r^2;
      s*r^3/b, (k-1)*b+r^2/(2*b), -s*r^2, r*(k-1/2);
      r*(k+1/2), -s*r^2, -(k-1)*b+3*r^2/(2*b), -s*r^3/b;
      -s*r^2, r*(k-1/2), -s*r^3/b, -k*b+r^2/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ))
    : Qᵀ = Q := by
  subst hQ
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Input2L4CoeffA612
