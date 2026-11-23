import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring
set_option autoImplicit false
open scoped BigOperators
namespace MFCPairing

theorem scalar_shift (w dw Tg Td : Complex) :
    (star w * Td - star Tg * dw).re =
      (star w * (Td - (1 / 2 : Complex) * dw)).re -
        (star dw * (Tg - (1 / 2 : Complex) * w)).re := by
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  norm_num
  ring

theorem shifted_green (w dw Tg Td : Fin 24 → Complex) :
    ((∑ i, star (w i) * Td i) - (∑ i, star (Tg i) * dw i)).re =
      (∑ i, star (w i) * (Td - (1 / 2 : Complex) • dw) i).re -
        (∑ i, star (dw i) * (Tg - (1 / 2 : Complex) • w) i).re := by
  simp only [Complex.sub_re, Complex.re_sum, ← Finset.sum_sub_distrib,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact scalar_shift (w i) (dw i) (Tg i) (Td i)

theorem pairing_sum (a b : Fin 24 → Complex) :
    (∑ i, (a i + b i)).re = (∑ i, a i).re + (∑ i, b i).re := by
  rw [Finset.sum_add_distrib, Complex.add_re]

end MFCPairing
