import Probe658
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
namespace Cutoff658
noncomputable def field (f : E → ℝ) (x : E) (eps delta : ℝ) (y : E) : E :=
  (Shell640.psi delta y * Inner650.theta x eps y) • Inner650.literalGreenField f x y

lemma psi_one {y : E} {delta : ℝ} (hd : 0 < delta) (hy : y ∈ ball (0:E) 1) :
    Shell640.psi delta y = 1 := by
  have hn : ‖y‖ < 1 := by simpa using hy
  simp [Shell640.psi, Shell640.chi, div_nonpos_of_nonpos_of_nonneg (by linarith : ‖y‖-1 ≤ 0) hd.le]
lemma psi_zero {y : E} {delta : ℝ} (hd : 0 < delta) (hy : 1+delta ≤ ‖y‖) :
    Shell640.psi delta y = 0 := by
  have ht : 1 ≤ (‖y‖-1)/delta := (one_le_div hd).2 (by linarith)
  simp [Shell640.psi, Shell640.chi, not_le.mpr (by linarith : 0 < (‖y‖-1)/delta), not_lt.mpr ht]
lemma psi_locally_zero {y : E} {delta : ℝ} (hd : 0 < delta) (hy : 1+delta < ‖y‖) :
    Shell640.psi delta =ᶠ[𝓝 y] (fun _ => 0) := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
  exact psi_zero hd hz.le
lemma psi_c1 {delta : ℝ} (hd : 0 < delta) : ContDiff ℝ 1 (Shell640.psi delta) := by
  apply contDiff_iff_contDiffAt.2
  intro y
  by_cases hy : y = 0
  · subst y
    apply (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : E => (1:ℝ)) 0).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds (show (0:E) ∈ ball 0 1 by simp)] with z hz
    exact psi_one hd hz
  · exact Shell640.chi_contDiff_one.contDiffAt.comp y
      (((contDiffAt_norm ℝ hy).sub contDiffAt_const).div_const delta)
lemma theta_c1 (x : E) {eps : ℝ} (he : 0 < eps) : ContDiff ℝ 1 (Inner650.theta x eps) := by
  apply contDiff_iff_contDiffAt.2
  intro y
  by_cases hy : y = x
  · subst y
    exact (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : E => (0:ℝ)) x).congr_of_eventuallyEq
      (theta_locally_zero he (by simpa using he))
  · exact contDiffAt_const.sub (Shell640.chi_contDiff_one.contDiffAt.comp y
      ((((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hy)).sub contDiffAt_const).div_const eps))
lemma grad_c1_at {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    ContDiffAt ℝ 1 (Inner650.grad f) y := by
  apply ContDiffAt.sum
  intro i _
  exact ((hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const).smul contDiffAt_const
lemma green_c1_at {f : E → ℝ} {x y : E} (hf : ContDiffAt ℝ 2 f y) (hy : y ≠ x) :
    ContDiffAt ℝ 1 (Inner650.literalGreenField f x) y := by
  have hg := Inner650.gamma_contDiffAt (sub_ne_zero.2 hy)
  exact ((hf.of_le (by norm_num)).smul ((grad_c1_at hg).comp y
    (contDiffAt_id.sub contDiffAt_const))).sub
    (((hg.of_le (by norm_num)).comp y (contDiffAt_id.sub contDiffAt_const)).smul (grad_c1_at hf))
lemma field_c1 (f : E → ℝ) (U : Set E) (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : E) {eps delta : ℝ} (he : 0 < eps) (hd : 0 < delta)
    (hUd : closedBall (0:E) (1+delta) ⊆ U) : ContDiff ℝ 1 (field f x eps delta) := by
  apply contDiff_iff_contDiffAt.2
  intro y
  by_cases hy : y = x
  · subst y
    apply (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : E => (0:E)) x).congr_of_eventuallyEq
    filter_upwards [theta_locally_zero he (show x ∈ ball x eps by simpa using he)] with z hz
    simp [field, hz]
  · by_cases hu : y ∈ U
    · exact ((psi_c1 hd).contDiffAt.mul (theta_c1 x he).contDiffAt).smul
        (green_c1_at (hf.contDiffAt (hU.mem_nhds hu)) hy)
    · have hn : 1+delta < ‖y‖ := lt_of_not_ge (fun hn => hu (hUd (by simpa using hn)))
      apply (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : E => (0:E)) y).congr_of_eventuallyEq
      filter_upwards [psi_locally_zero hd hn] with z hz
      simp [field, hz]
lemma field_support (f : E → ℝ) (x : E) (eps : ℝ) {delta : ℝ} (hd : 0 < delta) :
    HasCompactSupport (field f x eps delta) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:E) (1+delta))
  intro y hy
  have hn : 1+delta ≤ ‖y‖ := le_of_lt (lt_of_not_ge (by simpa using hy))
  simp [field, psi_zero hd hn]
theorem part_a (f : E → ℝ) (U : Set E) (hU : IsOpen U) (hBU : closedBall (0:E) 1 ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) (x : E) (hx : x ∈ ball (0:E) 1)
    (eps : ℝ) (heps : 0 < eps ∧ eps < (1-‖x‖)/4) (delta : ℝ) (hdelta : 0 < delta)
    (hUdelta : closedBall (0:E) (1+delta) ⊆ U) :
    ContDiff ℝ 1 (field f x eps delta) ∧ HasCompactSupport (field f x eps delta) :=
  ⟨field_c1 f U hU hf x heps.1 hdelta hUdelta, field_support f x eps hdelta⟩
end Cutoff658
