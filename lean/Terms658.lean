import Regularity658
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
namespace Cutoff658
lemma clm_continuousAt {L : E → E →L[ℝ] ℝ} {v : E → E} {y : E}
    (hL : ContinuousAt L y) (hv : ContinuousAt v y) : ContinuousAt (fun z => L z (v z)) y :=
  isBoundedBilinearMap_apply.continuous.continuousAt.comp (hL.prodMk hv)
noncomputable def term0 (f : E → ℝ) (x : E) (eps delta : ℝ) (y : E) : ℝ :=
  Shell640.psi delta y * Inner650.theta x eps y * divA f x y
noncomputable def term1 (f : E → ℝ) (x : E) (eps delta : ℝ) (y : E) : ℝ :=
  Shell640.psi delta y * fderiv ℝ (Inner650.theta x eps) y (Inner650.literalGreenField f x y)
noncomputable def term2 (f : E → ℝ) (x : E) (eps delta : ℝ) (y : E) : ℝ :=
  Inner650.theta x eps y * fderiv ℝ (Shell640.psi delta) y (Inner650.literalGreenField f x y)
lemma terms_zero_inner (f : E → ℝ) {x y : E} {eps delta : ℝ} (he : 0 < eps)
    (hy : y ∈ ball x eps) :
    term0 f x eps delta y = 0 ∧ term1 f x eps delta y = 0 ∧ term2 f x eps delta y = 0 := by
  have ht := theta_zero he hy
  have hdt : fderiv ℝ (Inner650.theta x eps) y = 0 := by
    rw [(theta_locally_zero he hy).fderiv_eq]; simp
  simp [term0, term1, term2, ht, hdt]
lemma terms_zero_outer (f : E → ℝ) (x y : E) (eps : ℝ) {delta : ℝ} (hd : 0 < delta)
    (hy : 1+delta < ‖y‖) :
    term0 f x eps delta y = 0 ∧ term1 f x eps delta y = 0 ∧ term2 f x eps delta y = 0 := by
  have hp := psi_zero hd hy.le
  have hdp : fderiv ℝ (Shell640.psi delta) y = 0 := by
    rw [(psi_locally_zero hd hy).fderiv_eq]; simp
  simp [term0, term1, term2, hp, hdp]
lemma terms_continuousAt (f : E → ℝ) (x y : E) {eps delta : ℝ} (he : 0 < eps) (hd : 0 < delta)
    (hf : ContDiffAt ℝ 2 f y) (hy : y ≠ x) :
    ContinuousAt (term0 f x eps delta) y ∧ ContinuousAt (term1 f x eps delta) y ∧
      ContinuousAt (term2 f x eps delta) y := by
  have ha := green_c1_at hf hy
  have hp := psi_c1 hd
  have ht := theta_c1 x he
  have hdiv : ContinuousAt (divA f x) y := by
    apply tendsto_finset_sum
    intro i _
    have hc : ContDiffAt ℝ 1 (fun z => Inner650.literalGreenField f x z i) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp y ha
    exact clm_continuousAt (hc.fderiv_right (m := 0) (by norm_num)).continuousAt continuousAt_const
  exact ⟨(hp.continuous.continuousAt.mul ht.continuous.continuousAt).mul hdiv,
    hp.continuous.continuousAt.mul (clm_continuousAt (ht.continuous_fderiv le_rfl).continuousAt ha.continuousAt),
    ht.continuous.continuousAt.mul (clm_continuousAt (hp.continuous_fderiv le_rfl).continuousAt ha.continuousAt)⟩
theorem terms_continuous (f : E → ℝ) (U : Set E) (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : E) {eps delta : ℝ} (he : 0 < eps) (hd : 0 < delta)
    (hUd : closedBall (0:E) (1+delta) ⊆ U) :
    Continuous (term0 f x eps delta) ∧ Continuous (term1 f x eps delta) ∧ Continuous (term2 f x eps delta) := by
  suffices h : ∀ y, ContinuousAt (term0 f x eps delta) y ∧ ContinuousAt (term1 f x eps delta) y ∧
      ContinuousAt (term2 f x eps delta) y from
    ⟨continuous_iff_continuousAt.2 (fun y => (h y).1), continuous_iff_continuousAt.2 (fun y => (h y).2.1),
      continuous_iff_continuousAt.2 (fun y => (h y).2.2)⟩
  intro y
  by_cases hy : y = x
  · subst y
    have hh : ∀ᶠ z in 𝓝 x, term0 f x eps delta z = 0 ∧ term1 f x eps delta z = 0 ∧ term2 f x eps delta z = 0 := by
      filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball x eps by simpa using he)] with z hz
      exact terms_zero_inner f he hz
    exact ⟨continuousAt_const.congr_of_eventuallyEq (hh.mono fun _ h => h.1),
      continuousAt_const.congr_of_eventuallyEq (hh.mono fun _ h => h.2.1),
      continuousAt_const.congr_of_eventuallyEq (hh.mono fun _ h => h.2.2)⟩
  · by_cases hu : y ∈ U
    · exact terms_continuousAt f x y he hd (hf.contDiffAt (hU.mem_nhds hu)) hy
    · have hn : 1+delta < ‖y‖ := lt_of_not_ge (fun hn => hu (hUd (by simpa using hn)))
      have hh : ∀ᶠ z in 𝓝 y, term0 f x eps delta z = 0 ∧ term1 f x eps delta z = 0 ∧ term2 f x eps delta z = 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hn] with z hz
        exact terms_zero_outer f x z eps hd hz
      exact ⟨continuousAt_const.congr_of_eventuallyEq (hh.mono fun _ h => h.1),
        continuousAt_const.congr_of_eventuallyEq (hh.mono fun _ h => h.2.1),
        continuousAt_const.congr_of_eventuallyEq (hh.mono fun _ h => h.2.2)⟩
theorem terms_support (f : E → ℝ) (x : E) (eps : ℝ) {delta : ℝ} (hd : 0 < delta) :
    HasCompactSupport (term0 f x eps delta) ∧ HasCompactSupport (term1 f x eps delta) ∧
    HasCompactSupport (term2 f x eps delta) := by
  have hz : ∀ y ∉ closedBall (0:E) (1+delta), term0 f x eps delta y = 0 ∧ term1 f x eps delta y = 0 ∧ term2 f x eps delta y = 0 := by
    intro y hy
    exact terms_zero_outer f x y eps hd (lt_of_not_ge (by simpa using hy))
  exact ⟨HasCompactSupport.intro (isCompact_closedBall (0:E) (1+delta)) (fun y hy => (hz y hy).1),
    HasCompactSupport.intro (isCompact_closedBall (0:E) (1+delta)) (fun y hy => (hz y hy).2.1),
    HasCompactSupport.intro (isCompact_closedBall (0:E) (1+delta)) (fun y hy => (hz y hy).2.2)⟩
theorem part_b (f : E → ℝ) (U : Set E) (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : E) {eps delta : ℝ} (he : 0 < eps) (hd : 0 < delta)
    (hUd : closedBall (0:E) (1+delta) ⊆ U) :
    Integrable (term0 f x eps delta) ∧ Integrable (term1 f x eps delta) ∧ Integrable (term2 f x eps delta) := by
  have hc := terms_continuous f U hU hf x he hd hUd
  have hk := terms_support f x eps hd
  exact ⟨hc.1.integrable_of_hasCompactSupport hk.1, hc.2.1.integrable_of_hasCompactSupport hk.2.1,
    hc.2.2.integrable_of_hasCompactSupport hk.2.2⟩
end Cutoff658
