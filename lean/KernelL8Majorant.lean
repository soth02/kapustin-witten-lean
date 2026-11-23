import KernelL8Near

/-! One epsilon-independent, integrable majorant for a rough L8 and L1
source. This permits the singular limit without a rough approximate-identity import. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace KWKernelL8Majorant
open KWTargetPerturbation KWDiracKernel KWKernelLocal KWKernelPointwise
open KWKernelCompactLimit KWKernelL8Near MeasureTheory Set Metric Real Filter

def localRadial (R : ℝ) : Point → ℝ :=
  (ball 0 R).indicator (fun x => 4*‖x‖^(-3:ℝ))

theorem radial_nonneg (R : ℝ) (x : Point) : 0 ≤ localRadial R x :=
  indicator_nonneg (fun x _ => by positivity) x

theorem radial_measurable (R : ℝ) : Measurable (localRadial R) :=
  (measurable_const.mul (measurable_norm.pow_const _)).indicator measurableSet_ball

theorem radial_power_integrable (R : ℝ) :
    Integrable (fun x : Point => localRadial R x ^ (6/5:ℝ)) := by
  apply ((product_integrable R).const_mul ((4:ℝ)^(6/5:ℝ))).mono'
    ((radial_measurable R).pow_const _).aestronglyMeasurable
  filter_upwards [KWKernelProductMajorant.ae_coordinates_nonzero] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (radial_nonneg R x) _)]
  by_cases hm : x ∈ ball (0:Point) R
  · have hn : ‖x‖ ≤ R := (by simpa [mem_ball, dist_zero_right] using hm : ‖x‖ < R).le
    simp only [localRadial, indicator_of_mem hm]
    calc
      _ = (4:ℝ)^(6/5:ℝ)*‖x‖^(-18/5:ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (norm_nonneg x)]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_power_bound R x hn hx) (by positivity)
  · simp only [localRadial, indicator_of_not_mem hm]
    rw [Real.zero_rpow (by norm_num : (6/5:ℝ) ≠ 0)]
    exact mul_nonneg (by positivity) (product_nonneg R x)

theorem reflected_radial_memLp (R : ℝ) (x : Point) :
    MemLp (fun y => localRadial R (x-y)) (ENNReal.ofReal (6/5:ℝ)) := by
  have hm : AEStronglyMeasurable (fun y => localRadial R (x-y)) volume :=
    ((radial_measurable R).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hm (by norm_num) (by simp)).mp
  simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 6/5),
    Real.norm_of_nonneg (radial_nonneg R _)] using (radial_power_integrable R).comp_sub_left x

def sourceMajorant (x : Point) (f : Point → ℝ) (y : Point) : ℝ :=
  localRadial 1 (x-y) * |(ball x 1).indicator f y| + 4*|f y|

theorem source_majorant_integrable (x : Point) (f : Point → ℝ)
    (hf : MemLp f 8) (hf1 : Integrable f) : Integrable (sourceMajorant x f) := by
  have hh := (restrict_L8_L6 x 1 (by norm_num) f hf).1
  have hh' : MemLp ((ball x 1).indicator f) (ENNReal.ofReal (6:ℝ)) := by simpa using hh
  letI := conjugate_six.ennrealOfReal
  exact ((reflected_radial_memLp 1 x).integrable_mul hh'.norm).add (hf1.norm.const_mul 4)

theorem source_majorant_bound (x : Point) (f : Point → ℝ) (epsilon : ℝ) (r c : Fin 8) :
    ∀ᵐ y : Point, ‖kernel epsilon (x-y) r c*f y‖ ≤ sourceMajorant x f y := by
  have ha : ∀ᵐ y : Point, y ≠ x := by
    rw [ae_iff]; simp
  filter_upwards [ha] with y hy
  have hn : x-y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hm : y ∈ ball x 1
  · have hm' : x-y ∈ ball (0:Point) 1 := by
      simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hm
    simp only [sourceMajorant, localRadial, indicator_of_mem hm', indicator_of_mem hm]
    exact (mul_le_mul_of_nonneg_right (kernel_bound epsilon (x-y) hn r c) (abs_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  · have hz : 1 ≤ ‖x-y‖ := by
      have hh : ¬ dist y x < 1 := hm
      simpa only [dist_eq_norm, norm_sub_rev] using le_of_not_gt hh
    have hk : |kernel epsilon (x-y) r c| ≤ 4 := by
      calc
        _ ≤ 4*‖x-y‖^(-3:ℝ) := kernel_bound epsilon _ hn r c
        _ ≤ 4*(1:ℝ)^(-3:ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hz (by norm_num)) (by norm_num)
        _ = 4 := by norm_num
    simpa [sourceMajorant, indicator_of_not_mem hm] using
      mul_le_mul_of_nonneg_right hk (abs_nonneg (f y))

end KWKernelL8Majorant
