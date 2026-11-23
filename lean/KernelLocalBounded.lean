import KernelLocalPairing

/-! Radius-linear actual-kernel pairing for bounded measurable local sources. -/
set_option autoImplicit false
noncomputable section
namespace KWKernelLocal
open KWTargetPerturbation KWDiracKernel KWKernelCompactLimit MeasureTheory Set Filter

theorem actual_bounded_pairing (R epsilon : ℝ) (hR : 0 ≤ R)
    (r c : Fin 8) (x : Point) (f : Point → ℝ)
    (hf : AEStronglyMeasurable f volume) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ y, |f y| ≤ M) (hw : ∀ y, f y ≠ 0 → ‖x-y‖ < R) :
    Integrable (fun y : Point => |kernel epsilon (x-y) r c| * |f y|) ∧
    (∫ y : Point, |kernel epsilon (x-y) r c| * |f y|) ≤ 16384 * R * M := by
  let g : Point → ℝ := fun y => truncatedKernel R epsilon r c (x-y) * M
  have hg : Integrable g := (reflected_truncated_integrable R epsilon r c x).mul_const M
  have hbound : ∀ y, |kernel epsilon (x-y) r c| * |f y| ≤ g y := by
    intro y
    by_cases hy : f y = 0
    · simp only [hy, abs_zero, mul_zero]
      exact mul_nonneg (truncated_nonneg R epsilon r c (x-y)) hM
    · have hyb : x-y ∈ Metric.ball (0 : Point) R := by
        simpa [Metric.mem_ball, dist_zero_right] using hw y hy
      dsimp [g]
      rw [truncatedKernel, indicator_of_mem hyb]
      exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _)
  have hi : Integrable (fun y : Point => |kernel epsilon (x-y) r c| * |f y|) := by
    apply hg.mono'
    · exact ((kernel_measurable epsilon r c).comp
        (measurable_const.sub measurable_id)).norm.aestronglyMeasurable.mul hf.norm
    · filter_upwards [] with y
      simpa [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))] using hbound y
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ y : Point, g y := integral_mono_ae hi hg (Eventually.of_forall hbound)
    _ = (∫ y : Point, truncatedKernel R epsilon r c (x-y))*M := integral_mul_const M _
    _ ≤ _ := mul_le_mul_of_nonneg_right (reflected_local_kernel_L1 R epsilon hR r c x) hM

end KWKernelLocal
