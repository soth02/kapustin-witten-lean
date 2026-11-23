import EP45S1464
set_option autoImplicit false
namespace KWEP2479
-- First-test obligation on reals, no analytic supplier.
theorem exp_bound (h : Real) (hh : |h| <= 1 / 2) :
    |1 - Real.exp (-2 * h)| <= 6 * |h| := by
  have hb := Real.abs_exp_sub_one_le (x := -2 * h) (by rw [abs_mul]; norm_num; linarith : |-2 * h| <= 1)
  rw [abs_sub_comm] at hb
  norm_num only [abs_mul, abs_neg, abs_of_pos (show (0:Real) < 2 by norm_num)] at hb
  trace_state
  nlinarith [abs_nonneg h]
theorem exp_le_three (h : Real) (hh : |h| <= 1 / 2) : Real.exp (-2 * h) <= 3 := by
  have hb := Real.abs_exp_sub_one_le (x := -2 * h) (by rw [abs_mul]; norm_num; linarith : |-2 * h| <= 1)
  norm_num only [abs_mul, abs_neg, abs_of_pos (show (0:Real) < 2 by norm_num)] at hb
  have := (abs_le.mp hb).2
  linarith
theorem ep2_algebra (s t q R a h : Real) (hR : 0 < R) (hRq : R <= q)
    (hs : 0 <= s) (hsq : s <= q) (ht : |t| <= R) (ha : a^2 <= R)
    (hh : |h| <= 1/2) :
    |(s^2 - (s^2 - 2*a^2*t + a^4)*Real.exp (-2*h)) / q^2| <=
      6*|h| + 9*a^2/R := by
  have hq : 0 < q := lt_of_lt_of_le hR hRq
  have hq2 : 0 < q^2 := sq_pos_of_pos hq
  have hd : |2*a^2*t-a^4| <= 3*a^2*R := by
    calc |2*a^2*t-a^4| <= |2*a^2*t| + |a^4| := abs_sub _ _
      _ = 2*a^2*|t| + a^4 := by rw [abs_mul, abs_of_nonneg (show 0 <= 2*a^2 by positivity), abs_of_nonneg (show 0 <= a^4 by positivity)]
      _ <= 2*a^2*R + a^2*R := by
        have h1 := mul_le_mul_of_nonneg_left ht (show 0 <= 2*a^2 by positivity)
        have h2 := mul_le_mul_of_nonneg_left ha (sq_nonneg a)
        nlinarith only [h1,h2]
      _ = 3*a^2*R := by ring
  have hnum : s^2-(s^2-2*a^2*t+a^4)*Real.exp (-2*h) =
      s^2*(1-Real.exp (-2*h)) + (2*a^2*t-a^4)*Real.exp (-2*h) := by ring
  have hb := exp_bound h hh
  have he := exp_le_three h hh
  have hE : 0 <= Real.exp (-2*h) := (Real.exp_pos _).le
  have hs2 : s^2 <= q^2 := sq_le_sq' (by linarith) hsq
  have hR2 : R^2 <= q^2 := sq_le_sq' (by linarith) hRq
  have hfirst : s^2*|1-Real.exp (-2*h)| / q^2 <= 6*|h| := by
    apply (div_le_iff₀ hq2).2
    exact le_trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
      (by nlinarith [mul_le_mul_of_nonneg_right hs2 (show 0 <= 6*|h| by positivity)])
  have hsecond : |2*a^2*t-a^4| * Real.exp (-2*h) / q^2 <= 9*a^2/R := by
    have hN : |2*a^2*t-a^4| * Real.exp (-2*h) <= 9*a^2*R := by
      calc _ <= (3*a^2*R)*3 := mul_le_mul hd he hE (by positivity)
           _ = _ := by ring
    calc _ <= 9*a^2*R/q^2 := div_le_div_of_nonneg_right hN hq2.le
      _ <= 9*a^2*R/R^2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hR) hR2
      _ = 9*a^2/R := by field_simp; ring
  rw [abs_div, abs_of_pos hq2, hnum]
  calc _ <= (|s^2*(1-Real.exp (-2*h))| + |(2*a^2*t-a^4)*Real.exp (-2*h)|) / q^2 :=
      div_le_div_of_nonneg_right (abs_add _ _) hq2.le
    _ = s^2*|1-Real.exp (-2*h)| / q^2 + |2*a^2*t-a^4| *Real.exp (-2*h)/q^2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s), abs_of_nonneg hE, add_div]
    _ <= _ := add_le_add hfirst hsecond
theorem first_negative : |1 - Real.exp (-2 * (-1/2 : Real))| <= 6 * |(-1/2 : Real)| :=
  exp_bound _ (by norm_num [abs_of_nonneg, abs_neg])
theorem first_positive : |1 - Real.exp (-2 * (1/4 : Real))| <= 6 * |(1/4 : Real)| :=
  exp_bound _ (by norm_num [abs_of_nonneg, abs_neg])
end KWEP2479

