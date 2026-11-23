import KernelProductMajorant
import KernelPointwise
import FractionalMajorantIntegral

/-! Exact compact product masses for the local L1 and L6/5 kernel estimates. -/
set_option autoImplicit false
noncomputable section
namespace KWKernelLocal
open KWTargetPerturbation MeasureTheory Set Real

def positiveLine (R : ℝ) : ℝ → ℝ :=
  (Ioc 0 R).indicator (fun t : ℝ => t ^ (-9/10 : ℝ))

def lineMajorant (R t : ℝ) : ℝ := positiveLine R t + positiveLine R (-t)

def productMajorant (R : ℝ) (x : Point) : ℝ := ∏ i : Fin 4, lineMajorant R (x i)

theorem positive_line_integrable (R : ℝ) : Integrable (positiveLine R) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (-9/10 : ℝ)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  exact hi.1.integrable_indicator measurableSet_Ioc

theorem line_integrable (R : ℝ) : Integrable (lineMajorant R) :=
  (positive_line_integrable R).add (positive_line_integrable R).comp_neg

theorem product_integrable (R : ℝ) : Integrable (productMajorant R) :=
  Integrable.fintype_prod (fun _ : Fin 4 => line_integrable R)

theorem line_nonneg (R t : ℝ) : 0 ≤ lineMajorant R t := by
  apply add_nonneg <;> apply indicator_nonneg <;> intro x hx
  all_goals exact Real.rpow_nonneg hx.1.le _

theorem product_nonneg (R : ℝ) (x : Point) : 0 ≤ productMajorant R x :=
  Finset.prod_nonneg (fun i _ => line_nonneg R (x i))

theorem line_on_box (R t : ℝ) (ht : t ≠ 0) (hR : |t| ≤ R) :
    lineMajorant R t = |t| ^ (-9/10 : ℝ) := by
  by_cases hp : 0 < t
  · have hm : t ∈ Ioc 0 R := ⟨hp, by simpa [abs_of_pos hp] using hR⟩
    have hn : -t ∉ Ioc 0 R := by intro h; linarith [h.1]
    simp [lineMajorant, positiveLine, hm, hn, abs_of_pos hp]
  · have hn : t < 0 := lt_of_le_of_ne (le_of_not_gt hp) ht
    have hm : -t ∈ Ioc 0 R := ⟨by linarith, by simpa [abs_of_neg hn] using hR⟩
    have hz : t ∉ Ioc 0 R := by intro h; linarith [h.1]
    simp [lineMajorant, positiveLine, hm, hz, abs_of_neg hn]

theorem inverse_power_bound (R : ℝ) (x : Point) (hR : ‖x‖ ≤ R)
    (hx : ∀ i : Fin 4, x i ≠ 0) : ‖x‖ ^ (-18/5 : ℝ) ≤ productMajorant R x := by
  have hi (i : Fin 4) : ‖x‖ ^ (-9/10 : ℝ) ≤ lineMajorant R (x i) := by
    rw [line_on_box R (x i) (hx i) ((norm_le_pi_norm x i).trans hR)]
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (hx i)) (norm_le_pi_norm x i)
      (by norm_num)
  have h := Finset.prod_le_prod
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => Real.rpow_nonneg (norm_nonneg x) (-9/10))
    (fun i _ => hi i)
  have hp : (‖x‖ ^ (-9/10 : ℝ)) ^ 4 = ‖x‖ ^ (-18/5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
    norm_num
  simpa [productMajorant, hp] using h

theorem positive_line_integral (R : ℝ) (hR : 0 ≤ R) :
    ∫ t : ℝ, positiveLine R t = 10 * R ^ (1/10 : ℝ) := by
  rw [positiveLine, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hR,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -9/10))]
  norm_num
  ring

theorem line_integral (R : ℝ) (hR : 0 ≤ R) :
    ∫ t : ℝ, lineMajorant R t = 20 * R ^ (1/10 : ℝ) := by
  simp only [lineMajorant]
  rw [integral_add (positive_line_integrable R) (positive_line_integrable R).comp_neg,
    integral_neg_eq_self, positive_line_integral R hR]
  ring

theorem product_integral (R : ℝ) (hR : 0 ≤ R) :
    ∫ x : Point, productMajorant R x = 160000 * R ^ (2/5 : ℝ) := by
  simp only [productMajorant]
  rw [integral_fintype_prod_eq_pow, line_integral R hR]
  have hp : (R ^ (1/10 : ℝ)) ^ 4 = R ^ (2/5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR]
    norm_num
  norm_num [mul_pow, hp]

theorem cube_positive_line_integral (R : ℝ) (hR : 0 ≤ R) :
    ∫ t : ℝ, KWKernelProductMajorant.positiveLine R t = 4 * R ^ (1/4 : ℝ) := by
  rw [KWKernelProductMajorant.positiveLine, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hR,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -3/4))]
  norm_num
  ring

theorem cube_line_integral (R : ℝ) (hR : 0 ≤ R) :
    ∫ t : ℝ, KWKernelProductMajorant.lineMajorant R t = 8 * R ^ (1/4 : ℝ) := by
  simp only [KWKernelProductMajorant.lineMajorant]
  rw [integral_add (KWKernelProductMajorant.positive_line_integrable R)
    (KWKernelProductMajorant.positive_line_integrable R).comp_neg,
    integral_neg_eq_self, cube_positive_line_integral R hR]
  ring

theorem cube_product_integral (R : ℝ) (hR : 0 ≤ R) :
    ∫ x : Point, KWKernelProductMajorant.productMajorant R x = 4096 * R := by
  simp only [KWKernelProductMajorant.productMajorant]
  rw [integral_fintype_prod_eq_pow, cube_line_integral R hR]
  have hp : (R ^ (1/4 : ℝ)) ^ 4 = R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR]
    norm_num
  norm_num [mul_pow, hp]

end KWKernelLocal
