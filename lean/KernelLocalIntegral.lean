import KernelLocalMajorant
import KernelCompactLimit

/-! Actual kernel local integrability, radius-linear L1 mass, and the
critical L6/5 mass with radius exponent1/3. All integrals have explicit
integrability guards proved from compact product majorants. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace KWKernelLocal
open KWTargetPerturbation KWDiracKernel KWKernelPointwise KWKernelCompactLimit
open MeasureTheory Set Filter Metric Real

def truncatedKernel (R epsilon : ℝ) (r c : Fin 8) : Point → ℝ :=
  (ball 0 R).indicator (fun x => |kernel epsilon x r c|)

theorem truncated_nonneg (R epsilon : ℝ) (r c : Fin 8) (x : Point) :
    0 ≤ truncatedKernel R epsilon r c x := by
  exact indicator_nonneg (fun x _ => abs_nonneg _) x

theorem truncated_measurable (R epsilon : ℝ) (r c : Fin 8) :
    Measurable (truncatedKernel R epsilon r c) :=
  (show Measurable (fun x : Point => |kernel epsilon x r c|) from
    (kernel_measurable epsilon r c).norm).indicator measurableSet_ball

theorem truncated_bound (R epsilon : ℝ) (r c : Fin 8) :
    ∀ᵐ x : Point, truncatedKernel R epsilon r c x ≤
      4 * KWKernelProductMajorant.productMajorant R x := by
  filter_upwards [KWKernelProductMajorant.ae_coordinates_nonzero] with x hx
  by_cases hmem : x ∈ ball (0 : Point) R
  · have hn : ‖x‖ ≤ R := (by simpa [mem_ball, dist_zero_right] using hmem : ‖x‖ < R).le
    have hzero : x ≠ 0 := fun h => hx 0 (congrFun h 0)
    simpa only [truncatedKernel, indicator_of_mem hmem] using
      (kernel_bound epsilon x hzero r c).trans
        (mul_le_mul_of_nonneg_left (KWKernelProductMajorant.inverse_cube_bound R x hn hx)
          (by norm_num))
  · simp only [truncatedKernel, indicator_of_not_mem hmem]
    exact mul_nonneg (by norm_num) (KWKernelProductMajorant.product_nonneg R x)

theorem truncated_integrable (R epsilon : ℝ) (r c : Fin 8) :
    Integrable (truncatedKernel R epsilon r c) := by
  apply ((KWKernelProductMajorant.product_integrable R).const_mul 4).mono'
    (truncated_measurable R epsilon r c).aestronglyMeasurable
  filter_upwards [truncated_bound R epsilon r c] with x hx
  simpa [Real.norm_of_nonneg (truncated_nonneg R epsilon r c x)] using hx

theorem local_kernel_L1 (R epsilon : ℝ) (hR : 0 ≤ R) (r c : Fin 8) :
    ∫ x : Point, truncatedKernel R epsilon r c x ≤ 16384 * R := by
  calc
    _ ≤ ∫ x : Point, 4 * KWKernelProductMajorant.productMajorant R x :=
      integral_mono_ae (truncated_integrable R epsilon r c)
        ((KWKernelProductMajorant.product_integrable R).const_mul 4)
        (truncated_bound R epsilon r c)
    _ = _ := by rw [integral_const_mul, cube_product_integral R hR]; ring

theorem truncated_power_bound (R epsilon : ℝ) (r c : Fin 8) :
    ∀ᵐ x : Point, (truncatedKernel R epsilon r c x) ^ (6/5 : ℝ) ≤
      (4 : ℝ) ^ (6/5 : ℝ) * productMajorant R x := by
  filter_upwards [KWKernelProductMajorant.ae_coordinates_nonzero] with x hx
  by_cases hmem : x ∈ ball (0 : Point) R
  · have hn : ‖x‖ ≤ R := (by simpa [mem_ball, dist_zero_right] using hmem : ‖x‖ < R).le
    have hzero : x ≠ 0 := fun h => hx 0 (congrFun h 0)
    simp only [truncatedKernel, indicator_of_mem hmem]
    calc
      _ ≤ (4 * ‖x‖ ^ (-3 : ℝ)) ^ (6/5 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) (kernel_bound epsilon x hzero r c) (by norm_num)
      _ = (4 : ℝ) ^ (6/5 : ℝ) * ‖x‖ ^ (-18/5 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (norm_nonneg x) _),
          ← Real.rpow_mul (norm_nonneg x)]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_power_bound R x hn hx) (by positivity)
  · simp only [truncatedKernel, indicator_of_not_mem hmem]
    rw [Real.zero_rpow (by norm_num : (6/5 : ℝ) ≠ 0)]
    exact mul_nonneg (by positivity) (product_nonneg R x)

theorem truncated_power_integrable (R epsilon : ℝ) (r c : Fin 8) :
    Integrable (fun x : Point => (truncatedKernel R epsilon r c x) ^ (6/5 : ℝ)) := by
  apply ((product_integrable R).const_mul ((4 : ℝ) ^ (6/5 : ℝ))).mono'
    ((truncated_measurable R epsilon r c).pow_const _).aestronglyMeasurable
  filter_upwards [truncated_power_bound R epsilon r c] with x hx
  simpa [Real.norm_of_nonneg (Real.rpow_nonneg (truncated_nonneg R epsilon r c x) _)] using hx

theorem local_kernel_power_integral (R epsilon : ℝ) (hR : 0 ≤ R) (r c : Fin 8) :
    ∫ x : Point, (truncatedKernel R epsilon r c x) ^ (6/5 : ℝ) ≤
      (4 : ℝ) ^ (6/5 : ℝ) * 160000 * R ^ (2/5 : ℝ) := by
  calc
    _ ≤ ∫ x : Point, (4 : ℝ) ^ (6/5 : ℝ) * productMajorant R x :=
      integral_mono_ae (truncated_power_integrable R epsilon r c)
        ((product_integrable R).const_mul _) (truncated_power_bound R epsilon r c)
    _ = _ := by rw [integral_const_mul, product_integral R hR]; ring

def localL65Constant : ℝ := 4 * (160000 : ℝ) ^ (5/6 : ℝ)

theorem local_kernel_L65 (R epsilon : ℝ) (hR : 0 ≤ R) (r c : Fin 8) :
    (∫ x : Point, (truncatedKernel R epsilon r c x) ^ (6/5 : ℝ)) ^ (5/6 : ℝ) ≤
      localL65Constant * R ^ (1/3 : ℝ) := by
  calc
    _ ≤ ((4 : ℝ) ^ (6/5 : ℝ) * 160000 * R ^ (2/5 : ℝ)) ^ (5/6 : ℝ) :=
      Real.rpow_le_rpow (integral_nonneg (fun x => Real.rpow_nonneg
        (truncated_nonneg R epsilon r c x) _))
        (local_kernel_power_integral R epsilon hR r c) (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hR _),
        Real.mul_rpow (by positivity) (by norm_num),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_mul hR]
      norm_num [localL65Constant]

end KWKernelLocal
