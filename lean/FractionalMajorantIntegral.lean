import FractionalMajorant
import Mathlib.MeasureTheory.Group.Integral

/-! Explicit mass and translation invariance of the compact fractional majorant.
Integrability is established independently of the totalized integral formulas. -/
set_option autoImplicit false
noncomputable section
namespace KWFractionalMajorant
open KWTargetPerturbation MeasureTheory Set Real

theorem positive_line_integral_one : ∫ t : ℝ, positiveLine 1 t = 6 := by
  rw [positiveLine, integral_indicator measurableSet_Ioc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -5/6))]
  norm_num

theorem line_integral_one : ∫ t : ℝ, lineMajorant 1 t = 12 := by
  simp only [lineMajorant]
  rw [integral_add (positive_line_integrable 1)
    (positive_line_integrable 1).comp_neg]
  rw [integral_neg_eq_self, positive_line_integral_one]
  norm_num

theorem product_integral_one : ∫ x : Point, productMajorant 1 x = 20736 := by
  simp only [productMajorant]
  rw [integral_fintype_prod_eq_pow]
  rw [line_integral_one]
  norm_num

theorem reflected_product_integrable (R : ℝ) (a : Point) :
    Integrable (fun x : Point => productMajorant R (a - x)) :=
  (product_integrable R).comp_sub_left a

theorem reflected_product_integrable_one (a : Point) :
    Integrable (fun x : Point => productMajorant 1 (a - x)) :=
  reflected_product_integrable 1 a

theorem translated_product_integrable (R : ℝ) (a : Point) :
    Integrable (fun x : Point => productMajorant R (x - a)) :=
  (product_integrable R).comp_sub_right a

theorem reflected_product_integral_one (a : Point) :
    ∫ x : Point, productMajorant 1 (a - x) = 20736 := by
  rw [integral_sub_left_eq_self, product_integral_one]

theorem translated_product_integral_one (a : Point) :
    ∫ x : Point, productMajorant 1 (x - a) = 20736 := by
  rw [integral_sub_right_eq_self, product_integral_one]

end KWFractionalMajorant
