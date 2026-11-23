import Divergence663
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
namespace Ball663
open Inner650
lemma psi_norm_le (delta : ℝ) (y : E) : ‖Shell640.psi delta y‖ ≤ 1 := by
  have h := Shell640.chi_range ((‖y‖-1)/delta)
  change |Shell640.chi ((‖y‖-1)/delta)| ≤ 1
  exact (abs_le.2 ⟨by linarith [h.1], h.2⟩)
lemma theta_norm_le (x : E) (eps : ℝ) (y : E) : ‖theta x eps y‖ ≤ 1 := by
  have h := Shell640.chi_range ((‖y-x‖-eps)/eps)
  change |1-Shell640.chi ((‖y-x‖-eps)/eps)| ≤ 1
  exact abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩
lemma theta_integrable (g : E → ℝ) (hg : Integrable g) (x : E) {eps : ℝ} (he : 0 < eps) :
    Integrable (fun y => theta x eps y * g y) :=
  hg.bdd_mul (Cutoff658.theta_c1 x he).continuous.aestronglyMeasurable ⟨1, theta_norm_le x eps⟩
theorem psi_limit_integrable (g : E → ℝ) (hg : Integrable g) :
    Tendsto (fun delta : ℝ => ∫ y, Shell640.psi delta y * g y) (𝓝[>] 0)
      (𝓝 (∫ y in ball (0:E) 1, g y)) := by
  rw [← integral_indicator measurableSet_ball]
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖)
  · filter_upwards [self_mem_nhdsWithin] with delta hd
    exact (Cutoff658.psi_c1 hd).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · filter_upwards [] with delta
    filter_upwards [] with y
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (psi_norm_le delta y) (norm_nonneg _)).trans_eq (one_mul _)
  · exact hg.norm
  · have hs : ∀ᵐ y : E, y ∉ sphere (0:E) 1 := by
      rw [ae_iff]
      have he : {y : E | ¬ y ∉ sphere (0:E) 1} = sphere (0:E) 1 := by ext y; simp only [mem_setOf_eq, not_not]
      rw [he]
      exact Measure.addHaar_sphere (volume : Measure E) (0:E) 1
    filter_upwards [hs] with y hy
    have hne : ‖y‖ ≠ 1 := by simpa using hy
    by_cases hlt : ‖y‖ < 1
    · have hyB : y ∈ ball (0:E) 1 := by simpa using hlt
      rw [indicator_of_mem hyB]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with delta hd
      simp [Cutoff658.psi_one hd hyB]
    · have hgt : 0 < ‖y‖-1 := by have := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm; linarith
      have hyB : y ∉ ball (0:E) 1 := by simpa using hlt
      rw [indicator_of_not_mem hyB]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hgt] with delta hd
      simp [Cutoff658.psi_zero hd.1 (by linarith [hd.2] : 1+delta ≤ ‖y‖)]
theorem theta_limit_integrable (g : E → ℝ) (hg : Integrable g) (x : E) :
    Tendsto (fun eps : ℝ => ∫ y, theta x eps y * g y) (𝓝[>] 0) (𝓝 (∫ y, g y)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖)
  · filter_upwards [self_mem_nhdsWithin] with eps he
    exact (theta_integrable g hg x he).aestronglyMeasurable
  · filter_upwards [] with eps
    filter_upwards [] with y
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (theta_norm_le x eps y) (norm_nonneg _)).trans_eq (one_mul _)
  · exact hg.norm
  · filter_upwards [ae_iff.2 (show volume {y : E | ¬ y ≠ x} = 0 by simp)] with y hy
    have hpos : 0 < ‖y-x‖/2 := by exact half_pos (norm_pos_iff.2 (sub_ne_zero.2 hy))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with eps he
    simp [theta_one_far he.1 (by linarith [he.2] : 2*eps ≤ ‖y-x‖)]
end Ball663
