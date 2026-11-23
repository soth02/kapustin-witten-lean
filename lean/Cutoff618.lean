import Potential459
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
namespace KWNewtonCutoff618
open KWP7Ball459

/-- Radial majorant (610 R3 a1-type): `‖x‖⁻²` truncated at radius `R`. -/
noncomputable def k2 (R : ℝ) (x : Space) : ℝ := if ‖x‖ < R then (‖x‖ ^ 2)⁻¹ else 0

/-- Radial majorant (610 R3 a0-type): `‖x‖⁻¹` truncated at radius `R`. -/
noncomputable def k1 (R : ℝ) (x : Space) : ℝ := if ‖x‖ < R then ‖x‖⁻¹ else 0

theorem finrank_space : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin

theorem k2_integrable {R : ℝ} (hR : 0 < R) : Integrable (k2 R) := by
  apply Integrable.of_integral_ne_zero
  have h := integral_fun_norm_addHaar (volume : Measure Space)
    (fun y : ℝ => if y < R then (y ^ 2)⁻¹ else 0)
  have hk : k2 R = fun x => (fun y : ℝ => if y < R then (y ^ 2)⁻¹ else 0) ‖x‖ := rfl
  rw [hk, h, finrank_space]
  have hpt : ∀ y ∈ Ioi (0:ℝ), y ^ (3 - 1) • (if y < R then (y ^ 2)⁻¹ else 0)
      = (Iio R).indicator (fun _ => (1:ℝ)) y := by
    intro y hy
    have hy0 : y ≠ 0 := ne_of_gt hy
    by_cases hyR : y < R
    · simp [hyR, hy0]
    · simp [hyR]
  have hin : ∫ y in Ioi (0:ℝ), y ^ (3 - 1) • (if y < R then (y ^ 2)⁻¹ else 0) = R := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_indicator_const _ measurableSet_Iio]
    simp [Measure.real, Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo,
      hR.le]
  rw [hin]
  have hb : 0 < (volume : Measure Space).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  simp [hb.ne', hR.ne']

theorem k1_nonneg (R : ℝ) (x : Space) : 0 ≤ k1 R x := by
  unfold k1; split_ifs <;> positivity

theorem k1_le {R : ℝ} (x : Space) : ‖k1 R x‖ ≤ R * k2 R x := by
  unfold k1 k2
  by_cases h : ‖x‖ < R
  · simp only [h, if_true]
    rcases eq_or_lt_of_le (norm_nonneg x) with h0 | h0
    · rw [← h0]; simp
    · rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0)]
      have e : ‖x‖⁻¹ = ‖x‖ * (‖x‖ ^ 2)⁻¹ := by
        rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
      rw [e]
      exact mul_le_mul_of_nonneg_right h.le (by positivity)
  · simp [h]

theorem k1_integrable {R : ℝ} (hR : 0 < R) : Integrable (k1 R) := by
  have hm : Measurable (k1 R) :=
    Measurable.ite (measurableSet_lt measurable_norm measurable_const) measurable_norm.inv
      measurable_const
  exact ((k2_integrable hR).const_mul R).mono' hm.aestronglyMeasurable
    (Eventually.of_forall (k1_le))

theorem lap_continuousOn {f : Space → ℝ} {U : Set Space} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) : ContinuousOn (lap f) U := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have h2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ f)) U := h1.fderiv_of_isOpen hU (by norm_num)
  have hc := h2.continuousOn
  unfold lap
  refine continuousOn_finset_sum _ fun i _ => ?_
  exact (hc.clm_apply continuousOn_const).clm_apply continuousOn_const

/-- Translation form of the 459 potential: `z = x + w`. -/
theorem newton_eq (f : Space → ℝ) (x : Space) :
    newton f x = -∫ w, (ball (0:Space) 1).indicator (lap f) (x + w) / (4 * Real.pi * ‖w‖) := by
  unfold newton
  congr 1
  rw [← integral_indicator measurableSet_ball]
  have hfun : (ball (0:Space) 1).indicator (fun z => lap f z / (4 * Real.pi * ‖x - z‖)) =
      fun z => (ball (0:Space) 1).indicator (lap f) z / (4 * Real.pi * ‖x - z‖) := by
    funext z; by_cases hz : z ∈ ball (0:Space) 1 <;> simp [hz]
  rw [hfun]
  refine (integral_add_left_eq_self (μ := volume)
    (fun z => (ball (0:Space) 1).indicator (lap f) z / (4 * Real.pi * ‖x - z‖)) x).symm.trans ?_
  congr 1
  funext w
  simp [sub_add_cancel_left]

theorem newton_continuousAt {f : Space → ℝ} {M0 M2 : ℝ} (hd : BallData f 0 1 M0 M2)
    (x0 : Space) : ContinuousAt (newton f) x0 := by
  obtain ⟨U, hU, hBU, hf, _hM0, hM2, _hb0, hb2⟩ := hd
  set G : Space → ℝ := (ball (0:Space) 1).indicator (lap f) with hG
  have hlap : ContinuousOn (lap f) (ball 0 1) :=
    (lap_continuousOn hU hf).mono (ball_subset_closedBall.trans hBU)
  have hGmeas : AEStronglyMeasurable G volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_ball).2
      (hlap.aestronglyMeasurable measurableSet_ball)
  have hGb : ∀ y, ‖G y‖ ≤ M2 := by
    intro y
    by_cases hy : y ∈ ball (0:Space) 1
    · rw [hG, indicator_of_mem hy]; exact hb2 y (ball_subset_closedBall hy)
    · rw [hG, indicator_of_not_mem hy]; simpa using hM2
  have hGsupp : ∀ y, G y ≠ 0 → ‖y‖ < 1 := by
    intro y hy
    by_contra h
    apply hy
    rw [hG, indicator_of_not_mem]
    simpa using h
  have heq : newton f = fun x => -∫ w, G (x + w) / (4 * Real.pi * ‖w‖) := funext (newton_eq f)
  rw [heq]
  apply ContinuousAt.neg
  have hR : 0 < ‖x0‖ + 2 := by positivity
  apply continuousAt_of_dominated (bound := fun w => M2 / (4 * Real.pi) * k1 (‖x0‖ + 2) w)
  · refine Eventually.of_forall fun x => ?_
    exact ((hGmeas.comp_measurePreserving (measurePreserving_add_left volume x)).aemeasurable.div
      (by fun_prop : Measurable fun w : Space => 4 * Real.pi * ‖w‖).aemeasurable).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds x0 one_pos] with x hx
    refine Eventually.of_forall fun w => ?_
    by_cases hGw : G (x + w) = 0
    · rw [hGw, zero_div, norm_zero]
      exact mul_nonneg (div_nonneg hM2 (by positivity)) (k1_nonneg _ _)
    · have h1 := hGsupp _ hGw
      rw [mem_ball, dist_eq_norm] at hx
      have hx' := norm_sub_norm_le x x0
      have hw' : ‖(x + w) - x‖ ≤ ‖x + w‖ + ‖x‖ := norm_sub_le _ _
      rw [add_sub_cancel_left] at hw'
      have hw : ‖w‖ < ‖x0‖ + 2 := by linarith
      have hk : k1 (‖x0‖ + 2) w = ‖w‖⁻¹ := by simp [k1, hw]
      rw [hk, norm_div, show ‖4 * Real.pi * ‖w‖‖ = 4 * Real.pi * ‖w‖ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)],
        show M2 / (4 * Real.pi) * ‖w‖⁻¹ = M2 / (4 * Real.pi * ‖w‖) by ring]
      exact div_le_div_of_nonneg_right (hGb _) (by positivity)
  · exact (k1_integrable hR).const_mul _
  · have hnull : volume (sphere (-x0) 1) = 0 := Measure.addHaar_sphere volume (-x0) 1
    filter_upwards [measure_zero_iff_ae_nmem.1 hnull] with w hw
    have hy : ‖x0 + w‖ ≠ 1 := by
      intro h; apply hw; rw [mem_sphere, dist_eq_norm, sub_neg_eq_add, add_comm]; exact h
    have hGc : ContinuousAt G (x0 + w) := by
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · have hmem : x0 + w ∈ ball (0:Space) 1 := by simpa using hlt
        refine (hlap.continuousAt (isOpen_ball.mem_nhds hmem)).congr ?_
        filter_upwards [isOpen_ball.mem_nhds hmem] with z hz
        rw [hG, indicator_of_mem hz]
      · have hopen : IsOpen {z : Space | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
        refine (continuousAt_const (y := (0:ℝ))).congr ?_
        filter_upwards [hopen.mem_nhds hgt] with z hz
        rw [hG, indicator_of_not_mem]
        simpa using (le_of_lt hz).not_lt
    exact ContinuousAt.div_const (hGc.comp (f := fun x : Space => x + w) (by fun_prop)) _

/-- Clause (b)-continuity of `NewtonPotentialProp`, at the literal 459 types. -/
theorem clause_b_continuity (f : Space → ℝ) (M0 M2 : ℝ) (hd : BallData f 0 1 M0 M2) :
    ContinuousOn (fun x => f x - newton f x) (closedBall (0 : Space) 1) := by
  have hN : ContinuousOn (newton f) (closedBall (0:Space) 1) :=
    fun x _ => (newton_continuousAt hd x).continuousWithinAt
  obtain ⟨U, _hU, hBU, hf, _⟩ := hd
  exact (hf.continuousOn.mono hBU).sub hN

end KWNewtonCutoff618
