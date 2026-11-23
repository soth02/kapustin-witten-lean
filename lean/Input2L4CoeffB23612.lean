import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
open scoped Matrix BigOperators
namespace Input2L4CoeffB23612

/-- Entry (2,0) of `Vᵀ*V - (Wᵀ*W+P+Qp)`, expanded with `b⁻¹`, `r⁻¹` as atoms, vanishes. -/
theorem diff_20 (k b r s : ℝ) (hb0 : b ≠ 0) (hr1 : r ≠ 0)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2) :
    b^2*k*(b⁻¹)*(r⁻¹) - b^2*(b⁻¹)*(r⁻¹)/2 - b*k*(r⁻¹) + 3*b*(r⁻¹)/2 + r*(b⁻¹) - (b⁻¹)*(r⁻¹) = 0 := by
  have hbu : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0
  have hrv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr1
  have hB : b ^ 1 * r ^ 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hb0) (pow_ne_zero _ hr1)
  refine (mul_eq_zero.mp ?_).resolve_left hB
  linear_combination (1) * hr + (0) * hs + (b^2*k*r*(r⁻¹) - b^2*r*(r⁻¹)/2 + r^2 - r*(r⁻¹)) * hbu + (b^2 - 1) * hrv

/-- Entry (2,1) of `Vᵀ*V - (Wᵀ*W+P+Qp)`, expanded with `b⁻¹`, `r⁻¹` as atoms, vanishes. -/
theorem diff_21 (k b r s : ℝ) (hb0 : b ≠ 0) (hr1 : r ≠ 0)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2) :
    b^2*s*(b⁻¹) - 2*b*s - r^2*s*(b⁻¹) + s*(b⁻¹) = 0 := by
  have hbu : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0
  have hrv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr1
  have hB : b ^ 1 * r ^ 0 ≠ 0 := mul_ne_zero (pow_ne_zero _ hb0) (pow_ne_zero _ hr1)
  refine (mul_eq_zero.mp ?_).resolve_left hB
  linear_combination (-s) * hr + (0) * hs + (b^2*s - r^2*s + s) * hbu + (0) * hrv

/-- Entry (2,2) of `Vᵀ*V - (Wᵀ*W+P+Qp)`, expanded with `b⁻¹`, `r⁻¹` as atoms, vanishes. -/
theorem diff_22 (k b r s : ℝ) (hb0 : b ≠ 0) (hr1 : r ≠ 0)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2) :
    b^4*k*(b⁻¹)^2*(r⁻¹)^2 - 9*b^4*(b⁻¹)^2*(r⁻¹)^2/4 - b^2*k^2*(b⁻¹)^2*(r⁻¹)^2 + b^2*k^2*(r⁻¹)^2 + b^2*k*(b⁻¹)^2*(r⁻¹)^2 - 2*b^2*k*(r⁻¹)^2 + 21*b^2*(b⁻¹)^2*(r⁻¹)^2/4 + b^2*(r⁻¹)^2 - 2*b*k*r*(b⁻¹)*(r⁻¹) + 2*b*r*(b⁻¹)*(r⁻¹) + k^2 + k + r^4*s^2*(b⁻¹)^2 + r^2*s^2 + 3*r^2*(b⁻¹)^2/4 - 4*(b⁻¹)^2*(r⁻¹)^2 + 5*(b⁻¹)^2/4 - 1/2 = 0 := by
  have hbu : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0
  have hrv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr1
  have hB : b ^ 2 * r ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hb0) (pow_ne_zero _ hr1)
  refine (mul_eq_zero.mp ?_).resolve_left hB
  linear_combination (b^2*k^2 - b^2*k - 5*b^2/4 + 2*r^4 + 11*r^2/4 + 4) * hr + (b^2*r^4 + r^6) * hs + (b^5*k*r^2*(b⁻¹)*(r⁻¹)^2 - 9*b^5*r^2*(b⁻¹)*(r⁻¹)^2/4 + b^4*k*r^2*(r⁻¹)^2 - 9*b^4*r^2*(r⁻¹)^2/4 - b^3*k^2*r^2*(b⁻¹)*(r⁻¹)^2 + b^3*k*r^2*(b⁻¹)*(r⁻¹)^2 + 21*b^3*r^2*(b⁻¹)*(r⁻¹)^2/4 - b^2*k^2*r^2*(r⁻¹)^2 - 2*b^2*k*r^3*(r⁻¹) + b^2*k*r^2*(r⁻¹)^2 + 2*b^2*r^3*(r⁻¹) + 21*b^2*r^2*(r⁻¹)^2/4 + b*r^6*s^2*(b⁻¹) + 3*b*r^4*(b⁻¹)/4 - 4*b*r^2*(b⁻¹)*(r⁻¹)^2 + 5*b*r^2*(b⁻¹)/4 + r^6*s^2 + 3*r^4/4 - 4*r^2*(r⁻¹)^2 + 5*r^2/4) * hbu + (b^4*k^2*r*(r⁻¹) + b^4*k^2 - b^4*k*r*(r⁻¹) - b^4*k - 5*b^4*r*(r⁻¹)/4 - 5*b^4/4 - b^2*k^2*r*(r⁻¹) - b^2*k^2 - 2*b^2*k*r^2 + b^2*k*r*(r⁻¹) + b^2*k + 2*b^2*r^2 + 21*b^2*r*(r⁻¹)/4 + 21*b^2/4 - 4*r*(r⁻¹) - 4) * hrv

/-- Entry (2,3) of `Vᵀ*V - (Wᵀ*W+P+Qp)`, expanded with `b⁻¹`, `r⁻¹` as atoms, vanishes. -/
theorem diff_23 (k b r s : ℝ) (hb0 : b ≠ 0) (hr1 : r ≠ 0)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2) :
    -b^2*r*s*(b⁻¹)^2 + 2*b*k*r^2*s*(b⁻¹)*(r⁻¹) - b*r^2*s*(b⁻¹)*(r⁻¹) - 2*k*r*s - r^3*s*(b⁻¹)^2 + r*s*(b⁻¹)^2 + r*s = 0 := by
  have hbu : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0
  have hrv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr1
  have hB : b ^ 2 * r ^ 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hb0) (pow_ne_zero _ hr1)
  refine (mul_eq_zero.mp ?_).resolve_left hB
  linear_combination (-r^2*s) * hr + (0) * hs + (-b^3*r^2*s*(b⁻¹) + 2*b^2*k*r^3*s*(r⁻¹) - b^2*r^3*s*(r⁻¹) - b^2*r^2*s - b*r^4*s*(b⁻¹) + b*r^2*s*(b⁻¹) - r^4*s + r^2*s) * hbu + (2*b^2*k*r^2*s - b^2*r^2*s) * hrv

/-- Entry (3,0) of `Vᵀ*V - (Wᵀ*W+P+Qp)`, expanded with `b⁻¹`, `r⁻¹` as atoms, vanishes. -/
theorem diff_30 (k b r s : ℝ) (hb0 : b ≠ 0) (hr1 : r ≠ 0)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2) :
    2*b*r*s*(r⁻¹) - 2*b*s = 0 := by
  have hbu : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0
  have hrv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr1
  have hB : b ^ 0 * r ^ 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hb0) (pow_ne_zero _ hr1)
  refine (mul_eq_zero.mp ?_).resolve_left hB
  linear_combination (0) * hr + (0) * hs + (0) * hbu + (2*b*r*s) * hrv

/-- Entry (3,2) of `Vᵀ*V - (Wᵀ*W+P+Qp)`, expanded with `b⁻¹`, `r⁻¹` as atoms, vanishes. -/
theorem diff_32 (k b r s : ℝ) (hb0 : b ≠ 0) (hr1 : r ≠ 0)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2) :
    -b^2*r*s*(b⁻¹)^2 + 2*b*k*r^2*s*(b⁻¹)*(r⁻¹) - b*r^2*s*(b⁻¹)*(r⁻¹) - 2*k*r*s - r^3*s*(b⁻¹)^2 + r*s*(b⁻¹)^2 + r*s = 0 := by
  have hbu : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0
  have hrv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr1
  have hB : b ^ 2 * r ^ 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hb0) (pow_ne_zero _ hr1)
  refine (mul_eq_zero.mp ?_).resolve_left hB
  linear_combination (-r^2*s) * hr + (0) * hs + (-b^3*r^2*s*(b⁻¹) + 2*b^2*k*r^3*s*(r⁻¹) - b^2*r^3*s*(r⁻¹) - b^2*r^2*s - b*r^4*s*(b⁻¹) + b*r^2*s*(b⁻¹) - r^4*s + r^2*s) * hbu + (2*b^2*k*r^2*s - b^2*r^2*s) * hrv

/-- Entry (3,3) of `Vᵀ*V - (Wᵀ*W+P+Qp)`, expanded with `b⁻¹`, `r⁻¹` as atoms, vanishes. -/
theorem diff_33 (k b r s : ℝ) (hb0 : b ≠ 0) (hr1 : r ≠ 0)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2) :
    -b^4*k*(b⁻¹)^2*(r⁻¹)^2 - 5*b^4*(b⁻¹)^2*(r⁻¹)^2/4 - b^2*k^2*(b⁻¹)^2*(r⁻¹)^2 + b^2*k^2*(r⁻¹)^2 + b^2*k*(b⁻¹)^2*(r⁻¹)^2 + 13*b^2*(b⁻¹)^2*(r⁻¹)^2/4 + k^2 - k + r^4*s^2*(b⁻¹)^2 + r^2*s^2 - r^2*(b⁻¹)^2/4 - 2*(b⁻¹)^2*(r⁻¹)^2 + (b⁻¹)^2/4 + 1/2 = 0 := by
  have hbu : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0
  have hrv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr1
  have hB : b ^ 2 * r ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hb0) (pow_ne_zero _ hr1)
  refine (mul_eq_zero.mp ?_).resolve_left hB
  linear_combination (b^2*k^2 - b^2*k - 5*b^2/4 + 2*r^4 + 7*r^2/4 + 2) * hr + (b^2*r^4 + r^6) * hs + (-b^5*k*r^2*(b⁻¹)*(r⁻¹)^2 - 5*b^5*r^2*(b⁻¹)*(r⁻¹)^2/4 - b^4*k*r^2*(r⁻¹)^2 - 5*b^4*r^2*(r⁻¹)^2/4 - b^3*k^2*r^2*(b⁻¹)*(r⁻¹)^2 + b^3*k*r^2*(b⁻¹)*(r⁻¹)^2 + 13*b^3*r^2*(b⁻¹)*(r⁻¹)^2/4 - b^2*k^2*r^2*(r⁻¹)^2 + b^2*k*r^2*(r⁻¹)^2 + 13*b^2*r^2*(r⁻¹)^2/4 + b*r^6*s^2*(b⁻¹) - b*r^4*(b⁻¹)/4 - 2*b*r^2*(b⁻¹)*(r⁻¹)^2 + b*r^2*(b⁻¹)/4 + r^6*s^2 - r^4/4 - 2*r^2*(r⁻¹)^2 + r^2/4) * hbu + (b^4*k^2*r*(r⁻¹) + b^4*k^2 - b^4*k*r*(r⁻¹) - b^4*k - 5*b^4*r*(r⁻¹)/4 - 5*b^4/4 - b^2*k^2*r*(r⁻¹) - b^2*k^2 + b^2*k*r*(r⁻¹) + b^2*k + 13*b^2*r*(r⁻¹)/4 + 13*b^2/4 - 2*r*(r⁻¹) - 2) * hrv

theorem l4_coeff_b23
    (k b r s : ℝ) (hb : 0 < b) (hr0 : 0 < r)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2)
    (V W P Qp : Matrix (Fin 4) (Fin 4) ℝ)
    (hV : V = (!![-k-1, s*r, (k-1)*b/r-r/b, s*r^2/b;
      s*r, -k, s*r^2/b, k*b/r;
      (k-2)*b/r-r/b, s*r^2/b, k, -s*r;
      s*r^2/b, (k-1)*b/r, -s*r, k-1] : Matrix (Fin 4) (Fin 4) ℝ))
    (hW : W = (!![-r/(2*b), 0, -1/2, 0;
      0, -r/(2*b), 0, -1/2;
      1/2, 0, -r/(2*b), 0;
      0, 1/2, 0, -r/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ))
    (hP : P = (!![-(12*b^4*k-5*b^4-4*b^2*k^2+4*b^2*k-3*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r, -(2*b^2*k-b^2-2)/(2*b*r), -s*r^2/b;
      -s*r, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+13*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*(b^2+1)/b, -b*(2*k-1)/(2*r);
      -(2*b^2*k-b^2-2)/(2*b*r), -s*(b^2+1)/b, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+21*b^2-16)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r*(b^2+2)/b^2;
      -s*r^2/b, -b*(2*k-1)/(2*r), -s*r*(b^2+2)/b^2, (4*b^4*k+5*b^4+4*b^2*k^2-4*b^2*k-13*b^2+8)/(4*b^2*r^2)+1/(4*b^2)+3/4] : Matrix (Fin 4) (Fin 4) ℝ))
    (hQp : Qp = (!![k-3/2+1/(2*b^2), -s*r*(2*b^2+1)/b^2, -(b/r)*(k+1/2), 2*s*b;
      -s*r*(2*b^2+1)/b^2, k-3/2-1/(2*b^2), 2*s*b, -(b/r)*(k-1/2);
      -(b/r)*(k+1/2), 2*s*b, -k-1/2-3/(2*b^2), s*r*(2*b^2+1)/b^2;
      2*s*b, -(b/r)*(k-1/2), s*r*(2*b^2+1)/b^2, -k-1/2-1/(2*b^2)] : Matrix (Fin 4) (Fin 4) ℝ))
    (i j : Fin 4) (hi : i = 2 ∨ i = 3) :
    (Vᵀ * V) i j = (Wᵀ * W + P + Qp) i j := by
  subst hV hW hP hQp
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hr1 : r ≠ 0 := ne_of_gt hr0
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val]
  · linear_combination diff_20 k b r s hb0 hr1 hr hs
  · linear_combination diff_21 k b r s hb0 hr1 hr hs
  · linear_combination diff_22 k b r s hb0 hr1 hr hs
  · linear_combination diff_23 k b r s hb0 hr1 hr hs
  · linear_combination diff_30 k b r s hb0 hr1 hr hs
  · ring
  · linear_combination diff_32 k b r s hb0 hr1 hr hs
  · linear_combination diff_33 k b r s hb0 hr1 hr hs


end Input2L4CoeffB23612
