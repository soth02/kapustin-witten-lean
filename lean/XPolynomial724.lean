import ModelFieldDeriv722
import BochnerModel721
set_option autoImplicit false
noncomputable section
namespace KWXBoundModel724
open KWKerRealSourceBindCore717 KWKerRealDomain722 KWModelFieldDeriv722

theorem coord_sq_le_Q (q : Space) (i : Fin 3) : (q i)^2 ≤ modelQ q := by
  fin_cases i
  · change q 0^2 ≤ modelQ q
    unfold modelQ
    nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)]
  · change q 1^2 ≤ modelQ q
    unfold modelQ
    nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)]
  · change q 2^2 ≤ modelQ q
    unfold modelQ
    nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)]

theorem pair_abs_le_Q (q : Space) (i j : Fin 3) : |q i * q j| ≤ modelQ q := by
  apply abs_le.mpr
  constructor <;> nlinarith [coord_sq_le_Q q i, coord_sq_le_Q q j,
    sq_nonneg (q i - q j), sq_nonneg (q i + q j)]

theorem quartic_bound (q : Space) (hq : 0 < q 2) (a b c d : Fin 3) :
    |q a * q b * q c * q d| ≤ modelQ q ^ 2 := by
  calc
    _ = |q a * q b| * |q c * q d| := by simp only [abs_mul]; ring
    _ ≤ modelQ q * modelQ q := mul_le_mul (pair_abs_le_Q q a b)
      (pair_abs_le_Q q c d) (abs_nonneg _) (modelQ_pos q hq).le
    _ = _ := by ring

theorem monomial_004 (q : Space) (hq : 0 < q 2) :
    |q 2 ^ 4| ≤ modelQ q ^ 2 := by
  convert quartic_bound q hq 2 2 2 2 using 1 <;> congr 1 <;> ring

theorem monomial_013 (q : Space) (hq : 0 < q 2) :
    |q 1 ^ 1 * q 2 ^ 3| ≤ modelQ q ^ 2 := by
  convert quartic_bound q hq 1 2 2 2 using 1 <;> congr 1 <;> ring

theorem monomial_022 (q : Space) (hq : 0 < q 2) :
    |q 1 ^ 2 * q 2 ^ 2| ≤ modelQ q ^ 2 := by
  convert quartic_bound q hq 1 1 2 2 using 1 <;> congr 1 <;> ring

theorem monomial_040 (q : Space) (hq : 0 < q 2) :
    |q 1 ^ 4| ≤ modelQ q ^ 2 := by
  convert quartic_bound q hq 1 1 1 1 using 1 <;> congr 1 <;> ring

theorem monomial_103 (q : Space) (hq : 0 < q 2) :
    |q 0 ^ 1 * q 2 ^ 3| ≤ modelQ q ^ 2 := by
  convert quartic_bound q hq 0 2 2 2 using 1 <;> congr 1 <;> ring

theorem monomial_112 (q : Space) (hq : 0 < q 2) :
    |q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2| ≤ modelQ q ^ 2 := by
  convert quartic_bound q hq 0 1 2 2 using 1 <;> congr 1 <;> ring

theorem monomial_130 (q : Space) (hq : 0 < q 2) :
    |q 0 ^ 1 * q 1 ^ 3| ≤ modelQ q ^ 2 := by
  convert quartic_bound q hq 0 1 1 1 using 1 <;> congr 1 <;> ring

theorem monomial_202 (q : Space) (hq : 0 < q 2) :
    |q 0 ^ 2 * q 2 ^ 2| ≤ modelQ q ^ 2 := by
  convert quartic_bound q hq 0 0 2 2 using 1 <;> congr 1 <;> ring

theorem monomial_220 (q : Space) (hq : 0 < q 2) :
    |q 0 ^ 2 * q 1 ^ 2| ≤ modelQ q ^ 2 := by
  convert quartic_bound q hq 0 0 1 1 using 1 <;> congr 1 <;> ring

theorem monomial_310 (q : Space) (hq : 0 < q 2) :
    |q 0 ^ 3 * q 1 ^ 1| ≤ modelQ q ^ 2 := by
  convert quartic_bound q hq 0 0 0 1 using 1 <;> congr 1 <;> ring

theorem monomial_400 (q : Space) (hq : 0 < q 2) :
    |q 0 ^ 4| ≤ modelQ q ^ 2 := by
  convert quartic_bound q hq 0 0 0 0 using 1 <;> congr 1 <;> ring

theorem polynomial_bound_0 (q : Space) (hq : 0 < q 2) :
    |(0 : ℝ)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(0 : ℝ)| ≤ (0 : ℝ) :=
    by simp
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_1 (q : Space) (hq : 0 < q 2) :
    |(-32 / 3 : ℝ) * (q 2 ^ 4)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(-32 / 3 : ℝ) * (q 2 ^ 4)| ≤ (32 / 3 : ℝ) * modelQ q ^ 2 :=
    by
      rw [abs_mul, show |(-32 / 3 : ℝ)| = (32 / 3 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_004 q hq)
        (show 0 ≤ (32 / 3 : ℝ) by norm_num)
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_2 (q : Space) (hq : 0 < q 2) :
    |(32 / 3 : ℝ) * (q 2 ^ 4)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(32 / 3 : ℝ) * (q 2 ^ 4)| ≤ (32 / 3 : ℝ) * modelQ q ^ 2 :=
    by
      rw [abs_mul, show |(32 / 3 : ℝ)| = (32 / 3 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_004 q hq)
        (show 0 ≤ (32 / 3 : ℝ) by norm_num)
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_3 (q : Space) (hq : 0 < q 2) :
    |(32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)| ≤ (32 / 3 : ℝ) * modelQ q ^ 2 :=
    by
      rw [abs_mul, show |(32 / 3 : ℝ)| = (32 / 3 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_013 q hq)
        (show 0 ≤ (32 / 3 : ℝ) by norm_num)
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_4 (q : Space) (hq : 0 < q 2) :
    |(-32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(-32 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)| ≤ (32 / 3 : ℝ) * modelQ q ^ 2 :=
    by
      rw [abs_mul, show |(-32 / 3 : ℝ)| = (32 / 3 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_013 q hq)
        (show 0 ≤ (32 / 3 : ℝ) by norm_num)
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_5 (q : Space) (hq : 0 < q 2) :
    |(-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(-8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)| ≤ (8 / 3 : ℝ) * modelQ q ^ 2 :=
    by
      rw [abs_mul, show |(-8 / 3 : ℝ)| = (8 / 3 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_013 q hq)
        (show 0 ≤ (8 / 3 : ℝ) by norm_num)
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_6 (q : Space) (hq : 0 < q 2) :
    |(8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)| ≤ (8 / 3 : ℝ) * modelQ q ^ 2 :=
    by
      rw [abs_mul, show |(8 / 3 : ℝ)| = (8 / 3 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_103 q hq)
        (show 0 ≤ (8 / 3 : ℝ) by norm_num)
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_7 (q : Space) (hq : 0 < q 2) :
    |(8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(8 / 3 : ℝ) * (q 1 ^ 1 * q 2 ^ 3)| ≤ (8 / 3 : ℝ) * modelQ q ^ 2 :=
    by
      rw [abs_mul, show |(8 / 3 : ℝ)| = (8 / 3 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_013 q hq)
        (show 0 ≤ (8 / 3 : ℝ) by norm_num)
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_8 (q : Space) (hq : 0 < q 2) :
    |(-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(-8 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)| ≤ (8 / 3 : ℝ) * modelQ q ^ 2 :=
    by
      rw [abs_mul, show |(-8 / 3 : ℝ)| = (8 / 3 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_103 q hq)
        (show 0 ≤ (8 / 3 : ℝ) by norm_num)
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_9 (q : Space) (hq : 0 < q 2) :
    |(-32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(-32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)| ≤ (32 / 3 : ℝ) * modelQ q ^ 2 :=
    by
      rw [abs_mul, show |(-32 / 3 : ℝ)| = (32 / 3 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_103 q hq)
        (show 0 ≤ (32 / 3 : ℝ) by norm_num)
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_10 (q : Space) (hq : 0 < q 2) :
    |(32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(32 / 3 : ℝ) * (q 0 ^ 1 * q 2 ^ 3)| ≤ (32 / 3 : ℝ) * modelQ q ^ 2 :=
    by
      rw [abs_mul, show |(32 / 3 : ℝ)| = (32 / 3 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_103 q hq)
        (show 0 ≤ (32 / 3 : ℝ) by norm_num)
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_11 (q : Space) (hq : 0 < q 2) :
    |(16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)| ≤ (16 : ℝ) * modelQ q ^ 2 + (4 : ℝ) * modelQ q ^ 2 + (4 : ℝ) * modelQ q ^ 2 :=
    (abs_add ((16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3)) ((4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1))).trans
      (add_le_add ((abs_add ((16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2)) ((4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3))).trans
      (add_le_add (by
      rw [abs_mul, show |(16 : ℝ)| = (16 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_112 q hq)
        (show 0 ≤ (16 : ℝ) by norm_num)) (by
      rw [abs_mul, show |(4 : ℝ)| = (4 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_130 q hq)
        (show 0 ≤ (4 : ℝ) by norm_num)))) (by
      rw [abs_mul, show |(4 : ℝ)| = (4 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_310 q hq)
        (show 0 ≤ (4 : ℝ) by norm_num)))
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_12 (q : Space) (hq : 0 < q 2) :
    |(8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 0 ^ 4)| ≤ (8 : ℝ) * modelQ q ^ 2 + (2 : ℝ) * modelQ q ^ 2 + (8 : ℝ) * modelQ q ^ 2 + (2 : ℝ) * modelQ q ^ 2 :=
    (abs_add ((8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4) + (-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2)) ((-2 : ℝ) * (q 0 ^ 4))).trans
      (add_le_add ((abs_add ((8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 1 ^ 4)) ((-8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2))).trans
      (add_le_add ((abs_add ((8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2)) ((2 : ℝ) * (q 1 ^ 4))).trans
      (add_le_add (by
      rw [abs_mul, show |(8 : ℝ)| = (8 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_022 q hq)
        (show 0 ≤ (8 : ℝ) by norm_num)) (by
      rw [abs_mul, show |(2 : ℝ)| = (2 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_040 q hq)
        (show 0 ≤ (2 : ℝ) by norm_num)))) (by
      rw [abs_mul, show |(-8 : ℝ)| = (8 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_202 q hq)
        (show 0 ≤ (8 : ℝ) by norm_num)))) (by
      rw [abs_mul, show |(-2 : ℝ)| = (2 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_400 q hq)
        (show 0 ≤ (2 : ℝ) by norm_num)))
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_13 (q : Space) (hq : 0 < q 2) :
    |(-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3) + (-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1)| ≤ (16 : ℝ) * modelQ q ^ 2 + (4 : ℝ) * modelQ q ^ 2 + (4 : ℝ) * modelQ q ^ 2 :=
    (abs_add ((-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2) + (-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3)) ((-4 : ℝ) * (q 0 ^ 3 * q 1 ^ 1))).trans
      (add_le_add ((abs_add ((-16 : ℝ) * (q 0 ^ 1 * q 1 ^ 1 * q 2 ^ 2)) ((-4 : ℝ) * (q 0 ^ 1 * q 1 ^ 3))).trans
      (add_le_add (by
      rw [abs_mul, show |(-16 : ℝ)| = (16 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_112 q hq)
        (show 0 ≤ (16 : ℝ) by norm_num)) (by
      rw [abs_mul, show |(-4 : ℝ)| = (4 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_130 q hq)
        (show 0 ≤ (4 : ℝ) by norm_num)))) (by
      rw [abs_mul, show |(-4 : ℝ)| = (4 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_310 q hq)
        (show 0 ≤ (4 : ℝ) by norm_num)))
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_14 (q : Space) (hq : 0 < q 2) :
    |(-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2) + (2 : ℝ) * (q 0 ^ 4)| ≤ (8 : ℝ) * modelQ q ^ 2 + (2 : ℝ) * modelQ q ^ 2 + (8 : ℝ) * modelQ q ^ 2 + (2 : ℝ) * modelQ q ^ 2 :=
    (abs_add ((-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4) + (8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2)) ((2 : ℝ) * (q 0 ^ 4))).trans
      (add_le_add ((abs_add ((-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2) + (-2 : ℝ) * (q 1 ^ 4)) ((8 : ℝ) * (q 0 ^ 2 * q 2 ^ 2))).trans
      (add_le_add ((abs_add ((-8 : ℝ) * (q 1 ^ 2 * q 2 ^ 2)) ((-2 : ℝ) * (q 1 ^ 4))).trans
      (add_le_add (by
      rw [abs_mul, show |(-8 : ℝ)| = (8 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_022 q hq)
        (show 0 ≤ (8 : ℝ) by norm_num)) (by
      rw [abs_mul, show |(-2 : ℝ)| = (2 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_040 q hq)
        (show 0 ≤ (2 : ℝ) by norm_num)))) (by
      rw [abs_mul, show |(8 : ℝ)| = (8 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_202 q hq)
        (show 0 ≤ (8 : ℝ) by norm_num)))) (by
      rw [abs_mul, show |(2 : ℝ)| = (2 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_400 q hq)
        (show 0 ≤ (2 : ℝ) by norm_num)))
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_15 (q : Space) (hq : 0 < q 2) :
    |(-32 / 3 : ℝ) * (q 2 ^ 4) + (-2 : ℝ) * (q 1 ^ 4) + (-4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (-2 : ℝ) * (q 0 ^ 4)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(-32 / 3 : ℝ) * (q 2 ^ 4) + (-2 : ℝ) * (q 1 ^ 4) + (-4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (-2 : ℝ) * (q 0 ^ 4)| ≤ (32 / 3 : ℝ) * modelQ q ^ 2 + (2 : ℝ) * modelQ q ^ 2 + (4 : ℝ) * modelQ q ^ 2 + (2 : ℝ) * modelQ q ^ 2 :=
    (abs_add ((-32 / 3 : ℝ) * (q 2 ^ 4) + (-2 : ℝ) * (q 1 ^ 4) + (-4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2)) ((-2 : ℝ) * (q 0 ^ 4))).trans
      (add_le_add ((abs_add ((-32 / 3 : ℝ) * (q 2 ^ 4) + (-2 : ℝ) * (q 1 ^ 4)) ((-4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2))).trans
      (add_le_add ((abs_add ((-32 / 3 : ℝ) * (q 2 ^ 4)) ((-2 : ℝ) * (q 1 ^ 4))).trans
      (add_le_add (by
      rw [abs_mul, show |(-32 / 3 : ℝ)| = (32 / 3 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_004 q hq)
        (show 0 ≤ (32 / 3 : ℝ) by norm_num)) (by
      rw [abs_mul, show |(-2 : ℝ)| = (2 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_040 q hq)
        (show 0 ≤ (2 : ℝ) by norm_num)))) (by
      rw [abs_mul, show |(-4 : ℝ)| = (4 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_220 q hq)
        (show 0 ≤ (4 : ℝ) by norm_num)))) (by
      rw [abs_mul, show |(-2 : ℝ)| = (2 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_400 q hq)
        (show 0 ≤ (2 : ℝ) by norm_num)))
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_16 (q : Space) (hq : 0 < q 2) :
    |(32 / 3 : ℝ) * (q 2 ^ 4) + (2 : ℝ) * (q 1 ^ 4) + (4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (2 : ℝ) * (q 0 ^ 4)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(32 / 3 : ℝ) * (q 2 ^ 4) + (2 : ℝ) * (q 1 ^ 4) + (4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (2 : ℝ) * (q 0 ^ 4)| ≤ (32 / 3 : ℝ) * modelQ q ^ 2 + (2 : ℝ) * modelQ q ^ 2 + (4 : ℝ) * modelQ q ^ 2 + (2 : ℝ) * modelQ q ^ 2 :=
    (abs_add ((32 / 3 : ℝ) * (q 2 ^ 4) + (2 : ℝ) * (q 1 ^ 4) + (4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2)) ((2 : ℝ) * (q 0 ^ 4))).trans
      (add_le_add ((abs_add ((32 / 3 : ℝ) * (q 2 ^ 4) + (2 : ℝ) * (q 1 ^ 4)) ((4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2))).trans
      (add_le_add ((abs_add ((32 / 3 : ℝ) * (q 2 ^ 4)) ((2 : ℝ) * (q 1 ^ 4))).trans
      (add_le_add (by
      rw [abs_mul, show |(32 / 3 : ℝ)| = (32 / 3 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_004 q hq)
        (show 0 ≤ (32 / 3 : ℝ) by norm_num)) (by
      rw [abs_mul, show |(2 : ℝ)| = (2 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_040 q hq)
        (show 0 ≤ (2 : ℝ) by norm_num)))) (by
      rw [abs_mul, show |(4 : ℝ)| = (4 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_220 q hq)
        (show 0 ≤ (4 : ℝ) by norm_num)))) (by
      rw [abs_mul, show |(2 : ℝ)| = (2 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_400 q hq)
        (show 0 ≤ (2 : ℝ) by norm_num)))
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_17 (q : Space) (hq : 0 < q 2) :
    |(2 : ℝ) * (q 1 ^ 4) + (4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (2 : ℝ) * (q 0 ^ 4)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(2 : ℝ) * (q 1 ^ 4) + (4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (2 : ℝ) * (q 0 ^ 4)| ≤ (2 : ℝ) * modelQ q ^ 2 + (4 : ℝ) * modelQ q ^ 2 + (2 : ℝ) * modelQ q ^ 2 :=
    (abs_add ((2 : ℝ) * (q 1 ^ 4) + (4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2)) ((2 : ℝ) * (q 0 ^ 4))).trans
      (add_le_add ((abs_add ((2 : ℝ) * (q 1 ^ 4)) ((4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2))).trans
      (add_le_add (by
      rw [abs_mul, show |(2 : ℝ)| = (2 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_040 q hq)
        (show 0 ≤ (2 : ℝ) by norm_num)) (by
      rw [abs_mul, show |(4 : ℝ)| = (4 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_220 q hq)
        (show 0 ≤ (4 : ℝ) by norm_num)))) (by
      rw [abs_mul, show |(2 : ℝ)| = (2 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_400 q hq)
        (show 0 ≤ (2 : ℝ) by norm_num)))
  nlinarith [sq_nonneg (modelQ q)]

theorem polynomial_bound_18 (q : Space) (hq : 0 < q 2) :
    |(-2 : ℝ) * (q 1 ^ 4) + (-4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (-2 : ℝ) * (q 0 ^ 4)| ≤ 24 * modelQ q ^ 2 := by
  have hh : |(-2 : ℝ) * (q 1 ^ 4) + (-4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2) + (-2 : ℝ) * (q 0 ^ 4)| ≤ (2 : ℝ) * modelQ q ^ 2 + (4 : ℝ) * modelQ q ^ 2 + (2 : ℝ) * modelQ q ^ 2 :=
    (abs_add ((-2 : ℝ) * (q 1 ^ 4) + (-4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2)) ((-2 : ℝ) * (q 0 ^ 4))).trans
      (add_le_add ((abs_add ((-2 : ℝ) * (q 1 ^ 4)) ((-4 : ℝ) * (q 0 ^ 2 * q 1 ^ 2))).trans
      (add_le_add (by
      rw [abs_mul, show |(-2 : ℝ)| = (2 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_040 q hq)
        (show 0 ≤ (2 : ℝ) by norm_num)) (by
      rw [abs_mul, show |(-4 : ℝ)| = (4 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_220 q hq)
        (show 0 ≤ (4 : ℝ) by norm_num)))) (by
      rw [abs_mul, show |(-2 : ℝ)| = (2 : ℝ) by norm_num [abs_div]]
      exact mul_le_mul_of_nonneg_left (monomial_400 q hq)
        (show 0 ≤ (2 : ℝ) by norm_num)))
  nlinarith [sq_nonneg (modelQ q)]

end KWXBoundModel724
