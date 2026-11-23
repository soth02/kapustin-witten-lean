import GmOffDiagDenominatorSixJet166
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GmOffDiagReciprocalSixJet1242
open GmOffDiagRadialDenominator160

theorem denominator_lower (a : ℕ) (ha : a = 1 ∨ a = 2)
    (x : ℝ) (hx : 1 ≤ x) : (1/4 : ℝ) ≤ d a x := by
  rcases ha with rfl | rfl
  · exact (column_one x hx).2.1
  · have h := (column_two x hx).2.1
    linarith

theorem denominator_ne (a : ℕ) (ha : a = 1 ∨ a = 2)
    (x : ℝ) (hx : 1 ≤ x) : d a x ≠ 0 := by
  have := denominator_lower a ha x hx
  linarith

theorem reciprocal_smooth (n a : ℕ) (ha : a = 1 ∨ a = 2)
    (x : ℝ) (hx : 1 ≤ x) :
    ContDiffAt ℝ n (fun y : ℝ => (d a y)⁻¹) x := by
  exact (GmOffDiagDenominatorSixJet166.d_smooth n a x (by linarith)).inv
    (denominator_ne a ha x hx)

theorem reciprocal_product (a : ℕ) (ha : a = 1 ∨ a = 2)
    (x : ℝ) (hx : 1 ≤ x) : d a x * (d a x)⁻¹ = 1 :=
  mul_inv_cancel₀ (denominator_ne a ha x hx)

theorem reciprocal_zero_bound (a : ℕ) (ha : a = 1 ∨ a = 2)
    (x : ℝ) (hx : 1 ≤ x) : |(d a x)⁻¹| ≤ 4 := by
  have hlo := denominator_lower a ha x hx
  have hp : 0 < d a x := by linarith
  rw [abs_of_pos (inv_pos.mpr hp)]
  calc
    (d a x)⁻¹ ≤ (1/4 : ℝ)⁻¹ := (inv_le_inv₀ hp (by norm_num)).mpr hlo
    _ = 4 := by norm_num

theorem reciprocal_first (a : ℕ) (ha : a = 1 ∨ a = 2)
    (x : ℝ) (hx : 1 ≤ x) :
    deriv (fun y : ℝ => (d a y)⁻¹) x = -deriv (d a) x / (d a x)^2 := by
  have hf : DifferentiableAt ℝ (d a) x :=
    (GmOffDiagDenominatorSixJet166.d_smooth 1 a x (by linarith)).differentiableAt
      (by norm_num)
  exact (hf.hasDerivAt.inv (denominator_ne a ha x hx)).deriv

theorem zero_product : d 1 0 * (d 1 0)⁻¹ = 0 := by
  norm_num [d_one]

theorem zero_product_not_one : d 1 0 * (d 1 0)⁻¹ ≠ 1 := by
  rw [zero_product]
  norm_num

theorem first_one (x : ℝ) (hx : 1 ≤ x) :
    deriv (fun y : ℝ => (d 1 y)⁻¹) x =
      -(4 * Real.exp (-8*x)) / (d 1 x)^2 := by
  rw [reciprocal_first 1 (Or.inl rfl) x hx]
  congr 2
  have he := ((hasDerivAt_id x).const_mul (-8 : ℝ)).exp
  have hd := ((hasDerivAt_const x (1 : ℝ)).sub he).div_const 2
  have heq : (fun y : ℝ => (1 - Real.exp (-8*y))/2) = d 1 := by
    funext y
    exact (d_one y).symm
  change HasDerivAt (fun y : ℝ => (1 - Real.exp (-8*y))/2)
    ((0 - Real.exp (-8*x) * (-8*1))/2) x at hd
  rw [heq] at hd
  convert hd.deriv using 1 <;> ring

theorem first_one_negative : deriv (fun y : ℝ => (d 1 y)⁻¹) 1 < 0 := by
  rw [first_one 1 (by norm_num)]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (by norm_num) (Real.exp_pos _)))
    (sq_pos_of_ne_zero (denominator_ne 1 (Or.inl rfl) 1 (by norm_num)))

end GmOffDiagReciprocalSixJet1242
