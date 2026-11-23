import GmFiniteCoordinateCertificate190
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open scoped BigOperators
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmCoordinateSixJetBound190
theorem power_bound (a : ℝ) (h : |a| ≤ 1) (n : ℕ) : |a ^ n| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg a) h

theorem radius_bounds (x b r : ℝ) (hb : 0 ≤ b) (hr : 0 < x^2+b)
    (he : r = Real.sqrt (x^2+b)) : 0 < r ∧ |x| ≤ r := by
  have hp : 0 < r := he ▸ Real.sqrt_pos.2 hr
  have hs : r^2 = x^2+b := he ▸ Real.sq_sqrt (le_of_lt hr)
  refine ⟨hp, ?_⟩
  have ha := sq_abs x
  nlinarith [abs_nonneg x]

theorem term_bound (c v z j X U W r : ℝ) (m k p q s h1 h2 : ℕ)
    (hr : 0 < r) (hv : |v| ≤ 1) (hz : |z| ≤ 1)
    (hx : |X| ≤ 1) (hu : |U| ≤ 1) (hw : |W| ≤ 1) :
    |c * v^h1 * z^h2 * j * X^p * U^q * W^s / r^(m-k)| ≤
      |c| * (|j| / r^(m-k)) := by
  rw [abs_div, abs_of_pos (pow_pos hr _), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (le_of_lt (pow_pos hr _))
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
  have h1' := power_bound v hv h1
  have h2' := power_bound z hz h2
  have hp := power_bound X hx p
  have hq := power_bound U hu q
  have hs := power_bound W hw s
  calc
    _ ≤ |c| * 1 * 1 * |j| * 1 * 1 * 1 := by gcongr
    _ = _ := by ring
end GmCoordinateSixJetBound190
