import Weighted663
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
namespace Ball663
open Inner650
lemma collar_exists (U : Set E) (hU : IsOpen U) (hBU : closedBall (0:E) 1 ⊆ U) :
    ∃ a : ℝ, 0 < a ∧ closedBall (0:E) (1+a) ⊆ U := by
  obtain ⟨a, ha, hsub⟩ := (isCompact_closedBall (0:E) 1).exists_cthickening_subset_open hU hBU
  refine ⟨a, ha, ?_⟩
  simpa only [cthickening_closedBall ha.le zero_le_one, add_comm a 1] using hsub
lemma density_integrableOn (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (x : E) {a : ℝ} (ha : 0 < a)
    (hUa : closedBall (0:E) (1+a) ⊆ U) :
    IntegrableOn (fun y => -gamma (y-x) * KWP7Ball459.lap f y) (closedBall (0:E) (1+a)) := by
  have hR : 0 < ‖x‖ + (1+a) + 1 := by linarith [norm_nonneg x]
  have hk := ((KWNewtonCutoff618.k1_integrable hR).comp_sub_right x).const_mul ((4*Real.pi)⁻¹)
  have hgamma : IntegrableOn (fun y : E => -gamma (y-x)) (closedBall (0:E) (1+a)) := by
    apply hk.integrableOn.congr_fun _ measurableSet_closedBall
    intro y hy
    have hn : ‖y‖ ≤ 1+a := by simpa using hy
    have hr : ‖x-y‖ < ‖x‖+(1+a)+1 := by have := norm_sub_le x y; linarith
    simp only [KWNewtonCutoff618.k1, hr, if_true, gamma, norm_sub_rev y x]
    field_simp
  exact hgamma.mul_continuousOn ((KWNewtonCutoff618.lap_continuousOn hU hf).mono hUa)
    (isCompact_closedBall (0:E) (1+a))
noncomputable def density (f : E → ℝ) (x : E) (a : ℝ) : E → ℝ :=
  (closedBall (0:E) (1+a)).indicator (fun y => -gamma (y-x) * KWP7Ball459.lap f y)
lemma density_integrable (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (x : E) {a : ℝ} (ha : 0 < a)
    (hUa : closedBall (0:E) (1+a) ⊆ U) : Integrable (density f x a) :=
  (density_integrableOn f U hU hf x ha hUa).integrable_indicator measurableSet_closedBall
lemma term0_eq_density (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (x y : E) {eps delta a : ℝ} (he : 0 < eps)
    (hd : 0 < delta) (hda : delta ≤ a) (hUa : closedBall (0:E) (1+a) ⊆ U) :
    Cutoff658.term0 f x eps delta y =
      Shell640.psi delta y * (theta x eps y * density f x a y) := by
  by_cases hyK : y ∈ closedBall (0:E) (1+a)
  · by_cases hy : y = x
    · subst y
      have ht := Cutoff658.theta_zero he (show x ∈ ball x eps by simpa using he)
      simp [Cutoff658.term0, ht]
    · rw [density, indicator_of_mem hyK]
      rw [Cutoff658.term0, divA_eq (hf.contDiffAt (hU.mem_nhds (hUa hyK))) hy]
      ring
  · have hn : 1+delta ≤ ‖y‖ := by
      have : ¬ ‖y‖ ≤ 1+a := by simpa using hyK
      linarith
    simp [Cutoff658.term0, Cutoff658.psi_zero hd hn]
theorem volume_delta_limit (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (x : E) {eps a : ℝ} (he : 0 < eps) (ha : 0 < a)
    (hUa : closedBall (0:E) (1+a) ⊆ U) :
    Tendsto (fun delta : ℝ => ∫ y, Cutoff658.term0 f x eps delta y) (𝓝[>] 0)
      (𝓝 (∫ y in ball (0:E) 1, theta x eps y * density f x a y)) := by
  have h := psi_limit_integrable (fun y => theta x eps y * density f x a y)
    (theta_integrable _ (density_integrable f U hU hf x ha hUa) x he)
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ha] with delta hd
  apply integral_congr_ae
  filter_upwards [] with y
  exact (term0_eq_density f U hU hf x y he hd.1 hd.2.le hUa).symm
theorem volume_eps_limit (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (x : E) {a : ℝ} (ha : 0 < a)
    (hUa : closedBall (0:E) (1+a) ⊆ U) :
    Tendsto (fun eps : ℝ => ∫ y in ball (0:E) 1, theta x eps y * density f x a y)
      (𝓝[>] 0) (𝓝 (-KWP7Ball459.newton f x)) := by
  have hg : Integrable ((ball (0:E) 1).indicator (density f x a)) :=
    (density_integrable f U hU hf x ha hUa).indicator measurableSet_ball
  have h := theta_limit_integrable ((ball (0:E) 1).indicator (density f x a)) hg x
  have heq (eps : ℝ) :
      (∫ y, theta x eps y * (ball (0:E) 1).indicator (density f x a) y) =
        ∫ y in ball (0:E) 1, theta x eps y * density f x a y := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ ball (0:E) 1 <;> simp [hy]
  simp_rw [heq] at h
  rw [integral_indicator measurableSet_ball] at h
  have hv : (∫ y in ball (0:E) 1, density f x a y) = -KWP7Ball459.newton f x := by
    rw [KWP7Ball459.newton, neg_neg]
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    have hyK : y ∈ closedBall (0:E) (1+a) := by
      have hn : ‖y‖ < 1 := by simpa using hy
      have : ‖y‖ ≤ 1+a := by linarith
      simpa using this
    rw [density, indicator_of_mem hyK]
    simp only [gamma, norm_sub_rev y x]
    ring
  rwa [hv] at h
end Ball663
