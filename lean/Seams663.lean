import Probe663
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace Ball663
open Inner650
lemma psi_one_near_pole {x y : E} {eps delta : ℝ}
    (he : eps < (1-‖x‖)/4) (hd : 0 < delta) (hy : ‖y-x‖ ≤ 2*eps) :
    Shell640.psi delta y = 1 := by
  apply Cutoff658.psi_one hd
  have hn : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by simpa using norm_add_le (y-x) x
  have hx := norm_nonneg x
  have hny : ‖y‖ < 1 := by linarith [norm_nonneg (y-x)]
  simpa using hny
lemma theta_one_far {x y : E} {eps : ℝ} (he : 0 < eps) (hy : 2*eps ≤ ‖y-x‖) :
    theta x eps y = 1 := by
  have hq : 1 ≤ (‖y-x‖-eps)/eps := (one_le_div he).2 (by linarith)
  simp [theta, Shell640.chi, not_le.mpr (by linarith : 0 < (‖y-x‖-eps)/eps), not_lt.mpr hq]
lemma theta_one_outer {x y : E} {eps : ℝ} (he : 0 < eps)
    (he' : eps < (1-‖x‖)/4) (hy : 1 ≤ ‖y‖) : theta x eps y = 1 := by
  apply theta_one_far he
  have hn : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by simpa using norm_add_le (y-x) x
  linarith
lemma term1_eq (f : E → ℝ) (x y : E) {eps delta : ℝ}
    (he : 0 < eps) (he' : eps < (1-‖x‖)/4) (hd : 0 < delta) :
    Cutoff658.term1 f x eps delta y = fderiv ℝ (theta x eps) y (literalGreenField f x y) := by
  by_cases hy : ‖y-x‖ ≤ 2*eps
  · simp [Cutoff658.term1, psi_one_near_pole he' hd hy]
  · have hq : 1 ≤ (‖y-x‖-eps)/eps := (one_le_div he).2 (by linarith [not_le.1 hy])
    simp [Cutoff658.term1, theta_fderiv_apply x y _ he, Shell640.chiD_of_one_le hq]
lemma psi_fderiv_zero_inner {y : E} {delta : ℝ} (hd : 0 < delta) (hy : ‖y‖ < 1) :
    fderiv ℝ (Shell640.psi delta) y = 0 := by
  have he : Shell640.psi delta =ᶠ[𝓝 y] (fun _ => (1:ℝ)) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
    exact Cutoff658.psi_one hd (by simpa using hz)
  rw [he.fderiv_eq]; simp
lemma term2_eq (f : E → ℝ) (x y : E) {eps delta : ℝ}
    (he : 0 < eps) (he' : eps < (1-‖x‖)/4) (hd : 0 < delta) :
    Cutoff658.term2 f x eps delta y = fderiv ℝ (Shell640.psi delta) y (literalGreenField f x y) := by
  by_cases hy : ‖y‖ < 1
  · simp [Cutoff658.term2, psi_fderiv_zero_inner hd hy]
  · simp [Cutoff658.term2, theta_one_outer he he' (le_of_not_gt hy)]
lemma punctured_open (U : Set E) (hU : IsOpen U) (x : E) (eps : ℝ) :
    IsOpen (U \ closedBall x (2*eps)) := hU.sdiff isClosed_closedBall
lemma sphere_in_punctured (U : Set E) (hBU : closedBall (0:E) 1 ⊆ U)
    (x : E) {eps : ℝ} (he : 0 < eps) (he' : eps < (1-‖x‖)/4) :
    sphere (0:E) 1 ⊆ U \ closedBall x (2*eps) := by
  intro y hy
  refine ⟨hBU (sphere_subset_closedBall hy), ?_⟩
  have hy1 : ‖y‖ = 1 := by simpa using hy
  have hn : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by simpa using norm_add_le (y-x) x
  rw [mem_closedBall, dist_eq_norm]
  linarith
lemma green_continuous_punctured (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (x : E) {eps : ℝ} (he : 0 < eps) :
    ContinuousOn (literalGreenField f x) (U \ closedBall x (2*eps)) := by
  intro y hy
  have hyx : y ≠ x := by
    intro h; subst y
    exact hy.2 (by simp; linarith)
  exact (Cutoff658.green_c1_at (hf.contDiffAt (hU.mem_nhds hy.1)) hyx).continuousAt.continuousWithinAt
theorem outer_limit (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hBU : closedBall (0:E) 1 ⊆ U) (hf : ContDiffOn ℝ 2 f U)
    (x : E) {eps : ℝ} (he : 0 < eps) (he' : eps < (1-‖x‖)/4) :
    Tendsto (fun delta : ℝ => ∫ y, Cutoff658.term2 f x eps delta y) (𝓝[>] 0)
      (𝓝 (-∫ w : sphere (0:E) 1, (inner (literalGreenField f x w) (w:E) : ℝ) ∂volume.toSphere)) := by
  have h := Shell640.outer_shell_limit_fderiv (literalGreenField f x)
    (U \ closedBall x (2*eps)) (punctured_open U hU x eps)
    (sphere_in_punctured U hBU x he he') (green_continuous_punctured f U hU hf x he)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with delta hd
  apply integral_congr_ae
  filter_upwards [] with y
  exact (term2_eq f x y he he' hd).symm
theorem inner_limit (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hBU : closedBall (0:E) 1 ⊆ U) (hf : ContDiffOn ℝ 2 f U)
    (x : E) (hx : x ∈ ball (0:E) 1) :
    Tendsto (fun eps : ℝ => ∫ y, fderiv ℝ (theta x eps) y (literalGreenField f x y))
      (𝓝[>] 0) (𝓝 (f x)) := by
  have h := Inner650.inner_shell_limit f U hU hBU hf x hx
  rw [KWVolume652.ball_volume] at h
  convert h using 1 <;> field_simp <;> ring
end Ball663
