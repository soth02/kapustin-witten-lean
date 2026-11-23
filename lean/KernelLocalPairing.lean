import KernelLocalIntegral

/-! Local actual-kernel pairing with a strong L6 scalar source. The cutoff
kernel has a genuine L6/5 norm; no potential mapping hypothesis is supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace KWKernelLocal
open KWTargetPerturbation KWDiracKernel MeasureTheory Set Real

theorem reflected_truncated_integrable (R epsilon : ℝ) (r c : Fin 8) (x : Point) :
    Integrable (fun y : Point => truncatedKernel R epsilon r c (x-y)) :=
  (truncated_integrable R epsilon r c).comp_sub_left x

theorem reflected_local_kernel_L1 (R epsilon : ℝ) (hR : 0 ≤ R)
    (r c : Fin 8) (x : Point) :
    ∫ y : Point, truncatedKernel R epsilon r c (x-y) ≤ 16384 * R := by
  rw [integral_sub_left_eq_self]
  exact local_kernel_L1 R epsilon hR r c

theorem reflected_truncated_memLp (R epsilon : ℝ) (r c : Fin 8) (x : Point) :
    MemLp (fun y : Point => truncatedKernel R epsilon r c (x-y))
      (ENNReal.ofReal (6/5 : ℝ)) := by
  have hm : AEStronglyMeasurable (fun y : Point => truncatedKernel R epsilon r c (x-y)) volume :=
    ((truncated_measurable R epsilon r c).comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hm (by norm_num) (by simp)).mp
  have hi := (truncated_power_integrable R epsilon r c).comp_sub_left x
  simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6/5),
    Real.norm_of_nonneg (truncated_nonneg R epsilon r c _)] using hi

theorem conjugate_six : (6/5 : ℝ).HolderConjugate 6 := by
  rw [Real.holderConjugate_iff]
  norm_num

theorem local_pairing_integrable (R epsilon : ℝ) (r c : Fin 8) (x : Point)
    (f : Point → ℝ) (hf : MemLp f 6) :
    Integrable (fun y : Point => truncatedKernel R epsilon r c (x-y) * |f y|) := by
  have hff : MemLp f (ENNReal.ofReal (6 : ℝ)) := by simpa using hf
  letI := conjugate_six.ennrealOfReal
  have hi := (reflected_truncated_memLp R epsilon r c x).integrable_mul hff.norm
  exact hi

theorem local_pairing_integral_bound (R epsilon : ℝ) (hR : 0 ≤ R)
    (r c : Fin 8) (x : Point) (f : Point → ℝ) (hf : MemLp f 6) :
    ∫ y : Point, truncatedKernel R epsilon r c (x-y) * |f y| ≤
      localL65Constant * R ^ (1/3 : ℝ) *
        (∫ y : Point, |f y| ^ (6 : ℝ)) ^ (1/6 : ℝ) := by
  have hff : MemLp f (ENNReal.ofReal (6 : ℝ)) := by simpa using hf
  have h := integral_mul_norm_le_Lp_mul_Lq conjugate_six
    (reflected_truncated_memLp R epsilon r c x) hff
  simp only [Real.norm_of_nonneg (truncated_nonneg R epsilon r c _), Real.norm_eq_abs] at h
  have hi : (∫ y : Point, (truncatedKernel R epsilon r c (x-y)) ^ (6/5 : ℝ)) =
      ∫ y : Point, (truncatedKernel R epsilon r c y) ^ (6/5 : ℝ) :=
    integral_sub_left_eq_self (fun y : Point => (truncatedKernel R epsilon r c y) ^ (6/5 : ℝ)) volume x
  rw [hi] at h
  norm_num only [one_div, inv_div, inv_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (local_kernel_L65 R epsilon hR r c)
    (Real.rpow_nonneg (integral_nonneg (fun y => Real.rpow_nonneg (abs_nonneg _) _)) _))

theorem six_norm_identity (f : Point → ℝ) (hf : MemLp f 6) :
    (∫ y : Point, |f y| ^ (6 : ℝ)) ^ (1/6 : ℝ) = (eLpNorm f 6 volume).toReal := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofReal]
  · norm_num [Real.norm_eq_abs]
  · exact Real.rpow_nonneg (integral_nonneg (fun y => Real.rpow_nonneg (norm_nonneg _) _)) _

theorem local_pairing_L6 (R epsilon : ℝ) (hR : 0 ≤ R)
    (r c : Fin 8) (x : Point) (f : Point → ℝ) (hf : MemLp f 6) :
    ∫ y : Point, truncatedKernel R epsilon r c (x-y) * |f y| ≤
      localL65Constant * R ^ (1/3 : ℝ) * (eLpNorm f 6 volume).toReal := by
  simpa only [six_norm_identity f hf] using local_pairing_integral_bound R epsilon hR r c x f hf

theorem actual_local_pairing (R epsilon : ℝ) (hR : 0 ≤ R)
    (r c : Fin 8) (x : Point) (f : Point → ℝ) (hf : MemLp f 6)
    (hw : ∀ y, f y ≠ 0 → ‖x-y‖ < R) :
    Integrable (fun y : Point => |kernel epsilon (x-y) r c| * |f y|) ∧
    (∫ y : Point, |kernel epsilon (x-y) r c| * |f y|) ≤
      localL65Constant * R ^ (1/3 : ℝ) * (eLpNorm f 6 volume).toReal := by
  have he : (fun y : Point => |kernel epsilon (x-y) r c| * |f y|) =
      (fun y : Point => truncatedKernel R epsilon r c (x-y) * |f y|) := by
    funext y
    by_cases hz : f y = 0
    · simp [hz]
    · have hy : x-y ∈ Metric.ball (0 : Point) R := by
        simpa [Metric.mem_ball, dist_zero_right] using hw y hz
      simp only [truncatedKernel, indicator_of_mem hy]
  rw [he]
  exact ⟨local_pairing_integrable R epsilon r c x f hf,
    local_pairing_L6 R epsilon hR r c x f hf⟩

end KWKernelLocal
