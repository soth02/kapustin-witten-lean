import RegularizedPotentialDerivative

noncomputable section
set_option autoImplicit false
namespace KWRegularizedPotentialDerivative
open KWTargetPerturbation KWDiracKernel KWKernelL8Potential MeasureTheory Set Filter Metric
open scoped Topology ContDiff

theorem compact_source_derivative_continuous
    (k g : Point → ℝ) (hk : ContDiff ℝ 1 k)
    (hg : Integrable g) (hc : HasCompactSupport g) :
    Continuous (fun x => ∫ y, g y • fderiv ℝ k (x-y)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hkc : Continuous (fderiv ℝ k) := hk.continuous_fderiv le_rfl
  let S : Set (Point × Point) := closedBall x₀ 1 ×ˢ tsupport g
  have hS : IsCompact S := (isCompact_closedBall x₀ 1).prod hc
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
    ((hkc.comp (continuous_fst.sub continuous_snd)).continuousOn)
  apply continuousAt_of_dominated (bound := fun y => ‖g y‖ * M)
  · exact Eventually.of_forall (fun x =>
      (compact_source_derivative_integrable k g hk hg hc x).aestronglyMeasurable)
  · filter_upwards [ball_mem_nhds x₀ (by norm_num : (0:ℝ)<1)] with x hx
    filter_upwards [] with y
    by_cases hy : g y = 0
    · simp [hy]
    · exact (norm_smul_le (g y) (fderiv ℝ k (x-y))).trans
        (mul_le_mul_of_nonneg_left
          (hM (x,y) ⟨ball_subset_closedBall hx, subset_tsupport g hy⟩) (norm_nonneg _))
  · exact hg.norm.mul_const M
  · exact Eventually.of_forall (fun y =>
      (continuous_const.smul (hkc.comp (continuous_id.sub continuous_const))).continuousAt)

theorem potentialDerivative_continuous (epsilon : ℝ) (he : epsilon ≠ 0) (r c : Fin 8)
    (g : Point → ℝ) (hg : Integrable g) (hc : HasCompactSupport g) :
    Continuous (potentialDerivative epsilon r c g) :=
  compact_source_derivative_continuous _ g ((kernel_smooth epsilon he r c).of_le (by norm_num)) hg hc

theorem regularized_potential_C1 (epsilon : ℝ) (he : epsilon ≠ 0) (r c : Fin 8)
    (g : Point → ℝ) (hg : Integrable g) (hc : HasCompactSupport g) :
    ContDiff ℝ 1 (potential epsilon r c g) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨potentialDerivative epsilon r c g,
    potentialDerivative_continuous epsilon he r c g hg hc,
    potential_hasFDerivAt epsilon he r c g hg hc⟩

end KWRegularizedPotentialDerivative
