import KernelL8Potential
import DiracKernelSmooth
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
set_option autoImplicit false
namespace KWRegularizedPotentialDerivative
open KWTargetPerturbation KWDiracKernel KWKernelL8Potential MeasureTheory Set Filter Metric
open scoped Topology ContDiff

theorem compact_source_smul_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Point → ℝ) (hg : Integrable g) (hc : HasCompactSupport g)
    (A : Point → F) (hA : Continuous A) : Integrable (fun y => g y • A y) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hA.continuousOn
  apply (hg.norm.mul_const M).mono' (hg.aestronglyMeasurable.smul hA.aestronglyMeasurable)
  filter_upwards [] with y
  by_cases hy : g y = 0
  · simp [hy]
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM y (subset_tsupport g hy)) (norm_nonneg _)

theorem compact_source_derivative_integrable
    (k g : Point → ℝ) (hk : ContDiff ℝ 1 k)
    (hg : Integrable g) (hc : HasCompactSupport g) (x : Point) :
    Integrable (fun y => g y • fderiv ℝ k (x-y)) :=
  compact_source_smul_integrable g hg hc _
    ((hk.continuous_fderiv le_rfl).comp (continuous_const.sub continuous_id))

/-- Differentiating the smooth kernel requires no derivative of the compact
integrable source. A fixed compact product supplies the dominating derivative
bound uniformly on a neighborhood of the evaluation point. -/
theorem compact_source_hasFDerivAt
    (k g : Point → ℝ) (hk : ContDiff ℝ 1 k)
    (hg : Integrable g) (hc : HasCompactSupport g) (x₀ : Point) :
    HasFDerivAt (fun x => ∫ y, k (x-y) * g y)
      (∫ y, g y • fderiv ℝ k (x₀-y)) x₀ := by
  have hkd : Differentiable ℝ k := hk.differentiable le_rfl
  have hkc : Continuous (fderiv ℝ k) := hk.continuous_fderiv le_rfl
  let S : Set (Point × Point) := closedBall x₀ 1 ×ˢ tsupport g
  have hS : IsCompact S := (isCompact_closedBall x₀ 1).prod hc
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
    ((hkc.comp (continuous_fst.sub continuous_snd)).continuousOn)
  have hd : HasFDerivAt (fun x => ∫ y, g y • k (x-y))
      (∫ y, g y • fderiv ℝ k (x₀-y)) x₀ := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun (x y : Point) => g y • k (x-y))
      (F' := fun (x y : Point) => g y • fderiv ℝ k (x-y))
      (μ := volume) (x₀ := x₀)
      (ε := (1 : ℝ)) (bound := fun y => ‖g y‖ * M) (by norm_num)
    · exact Eventually.of_forall (fun x =>
        hg.aestronglyMeasurable.smul ((hk.continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable))
    · exact compact_source_smul_integrable g hg hc _
        (hk.continuous.comp (continuous_const.sub continuous_id))
    · exact (compact_source_derivative_integrable k g hk hg hc x₀).aestronglyMeasurable
    · filter_upwards [] with y
      intro x hx
      by_cases hy : g y = 0
      · simp [hy]
      · exact (norm_smul_le (g y) (fderiv ℝ k (x-y))).trans
          (mul_le_mul_of_nonneg_left
            (hM (x,y) ⟨ball_subset_closedBall hx, subset_tsupport g hy⟩) (norm_nonneg _))
    · exact hg.norm.mul_const M
    · filter_upwards [] with y
      intro x _
      have hd := ((hkd (x-y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub (hasFDerivAt_const y x))).const_smul (g y)
      simpa only [sub_zero, ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using hd
  convert hd using 1
  funext x
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [smul_eq_mul, mul_comm]

end KWRegularizedPotentialDerivative
