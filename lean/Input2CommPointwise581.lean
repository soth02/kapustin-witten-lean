import Input2ActualAngularPrincipal268
import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946
open scoped BigOperators

namespace Input2CommPointwise581

theorem comm_pointwise
    (hT : ∀ (omega : Sphere3) (j : Fin 3) (z : CValue),
      ‖Input2ActualAngularPrincipal268.tangentialC (fun i => (omega : Euc3) i) j z‖ ≤ 2 * ‖z‖)
    (omega : Sphere3) (a : Fin 3 → ℝ) (z : CValue) :
    ‖∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => (omega : Euc3) i) j
        (((a j : ℝ) : ℂ) • z)‖ ^ 2 ≤ 12 * (∑ j : Fin 3, a j ^ 2) * ‖z‖ ^ 2 := by
  have hsum :
      ‖∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => (omega : Euc3) i) j
        (((a j : ℝ) : ℂ) • z)‖ ≤ 2 * (∑ j : Fin 3, |a j|) * ‖z‖ := by
    calc
      _ ≤ ∑ j : Fin 3, ‖Input2ActualAngularPrincipal268.tangentialC
          (fun i => (omega : Euc3) i) j (((a j : ℝ) : ℂ) • z)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin 3, 2 * ‖((a j : ℝ) : ℂ) • z‖ :=
        Finset.sum_le_sum (fun j _ => hT omega j _)
      _ = 2 * (∑ j : Fin 3, |a j|) * ‖z‖ := by
        simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
  have hcs : (∑ j : Fin 3, |a j|) ^ 2 ≤ 3 * (∑ j : Fin 3, a j ^ 2) := by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin 3 => |a j|))
  have hsquare := mul_self_le_mul_self (norm_nonneg _) hsum
  have hscaled := mul_le_mul_of_nonneg_right hcs (sq_nonneg ‖z‖)
  nlinarith [hsquare, hscaled]

end Input2CommPointwise581
