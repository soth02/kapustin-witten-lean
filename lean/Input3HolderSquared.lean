import Input3HolderSlice

set_option autoImplicit false
open MeasureTheory Input3HolderRadial
namespace Input3HolderSlice

theorem slice_squared {t C D : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {f : Space → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : MemLp f 2 cube) (hm : MemLp (moment f) 2 cube)
    (hc : (∫ x, f x ^ 2 ∂cube) ≤ C * (t⁻¹)^5)
    (hd : (∫ x, moment f x ^ 2 ∂cube) ≤ D * t⁻¹) :
    Integrable (fun x => (‖x‖+t)^(1/3:ℝ) * f x) cube ∧
    (∫ x, (‖x‖+t)^(1/3:ℝ) * f x ∂cube) ≤
      factor * (Real.sqrt C + Real.sqrt D) * t^(-(2/3):ℝ) := by
  apply slice ht hf0 hf hm
  · unfold l2
    apply (Real.rpow_le_rpow (integral_nonneg (fun _ => sq_nonneg _)) hc (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
    rw [Real.mul_rpow hC (by positivity),Real.sqrt_eq_rpow,← Real.rpow_natCast,
      ← Real.rpow_neg_one,← Real.rpow_mul ht.le,← Real.rpow_mul ht.le]
    norm_num
  · unfold l2
    apply (Real.rpow_le_rpow (integral_nonneg (fun _ => sq_nonneg _)) hd (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
    rw [Real.mul_rpow hD (by positivity),Real.sqrt_eq_rpow,← Real.rpow_neg_one,← Real.rpow_mul ht.le]
    norm_num

end Input3HolderSlice
