import Final609
import Rescale609
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace KWSBM646
open KWP7Ball459 KWHGrad609

/-- 592 radial average A(r) = ∫_{B(0,1)} v (a + r y) dy (E4/E6 object). -/
noncomputable def ballAvg (v : Space → ℝ) (a : Space) (r : ℝ) : ℝ :=
  ∫ y in Metric.ball (0 : Space) 1, v (a + r • y)

/-- Named residual (E3 Fubini + E4 differentiation combined): A has derivative 0 on the
admissible positive radii. NOT assumed by any theorem except as an explicit binder. -/
noncomputable def DerivZero646 : Prop :=
  ∀ (v : Space → ℝ), HarmonicBall v → ∀ (a : Space) (r : ℝ), 0 < r → ‖a‖ + r < 1 →
    HasDerivAt (ballAvg v a) 0 r

theorem mem_ball_aux (a y : Space) (r : ℝ) (hy : ‖y‖ ≤ 1) (hr : |r| < 1 - ‖a‖) :
    a + r • y ∈ Metric.ball (0 : Space) 1 := by
  rw [mem_ball_zero_iff]
  have h1 : |r| * ‖y‖ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hy (abs_nonneg r)
  calc ‖a + r • y‖ ≤ ‖a‖ + ‖r • y‖ := norm_add_le _ _
    _ = ‖a‖ + |r| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ < 1 := by linarith

theorem instFin646 : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space) 1)) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

/-- E6 (continuity at radius 0), dominated convergence with the compact bound of v. -/
theorem ballAvg_continuousAt_zero (v : Space → ℝ) (hB : HarmonicBall v) (a : Space)
    (ha : ‖a‖ < 1) : ContinuousAt (ballAvg v a) 0 := by
  haveI := instFin646
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space) 1).exists_bound_of_continuousOn hB.1
  have hδ0 : 0 < 1 - ‖a‖ := by linarith
  have hnhds : Metric.ball (0 : ℝ) (1 - ‖a‖) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ0
  have hmem : ∀ r ∈ Metric.ball (0 : ℝ) (1 - ‖a‖), ∀ y ∈ Metric.ball (0 : Space) 1,
      a + r • y ∈ Metric.closedBall (0 : Space) 1 := by
    intro r hr y hy
    refine Metric.ball_subset_closedBall (mem_ball_aux a y r ?_ ?_)
    · exact (mem_ball_zero_iff.1 hy).le
    · simpa [Real.dist_eq] using hr
  apply continuousAt_of_dominated (bound := fun _ => C)
  · filter_upwards [hnhds] with r hr
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_ball
    have hc : ContinuousOn (fun y : Space => a + r • y) (Metric.ball 0 1) :=
      (continuous_const.add (continuous_const.smul continuous_id)).continuousOn
    exact hB.1.comp hc (hmem r hr)
  · filter_upwards [hnhds] with r hr
    refine ae_restrict_of_forall_mem measurableSet_ball ?_
    intro y hy
    exact hC _ (hmem r hr y hy)
  · exact integrable_const C
  · refine ae_restrict_of_forall_mem measurableSet_ball ?_
    intro y _
    have hcl : Metric.closedBall (0 : Space) 1 ∈ 𝓝 a :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ha))
        Metric.ball_subset_closedBall
    have hcont : ContinuousAt v a := hB.1.continuousAt hcl
    have h1 : ContinuousAt (fun r : ℝ => a + r • y) 0 := by fun_prop
    exact ContinuousAt.comp_of_eq hcont h1 (by simp)

theorem ballAvg_zero (v : Space → ℝ) (a : Space) :
    ballAvg v a 0 = (volume (Metric.ball (0 : Space) 1)).toReal * v a := by
  simp [ballAvg, setIntegral_const, smul_eq_mul, Measure.real]

/-- E6 (constancy on (0, t]) from the named derivative residual. -/
theorem ballAvg_const (hD : DerivZero646) (v : Space → ℝ) (hB : HarmonicBall v) (a : Space)
    (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (hat : ‖a‖ + t < 1) :
    ballAvg v a t = ballAvg v a s := by
  have hd : ∀ x ∈ Set.Icc s t, HasDerivAt (ballAvg v a) 0 x := fun x hx =>
    hD v hB a x (by linarith [hx.1]) (by linarith [hx.2])
  have h := constant_of_has_deriv_right_zero (f := ballAvg v a) (a := s) (b := t)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
  exact h t ⟨hst, le_rfl⟩

/-- E6 assembly + E7: SolidBallMean578 from the named residual DerivZero646. -/
theorem solidBallMean_of_derivZero (hD : DerivZero646) : SolidBallMean578 := by
  intro v hB a t ht hat
  have ha : ‖a‖ < 1 := by linarith
  have h1 : Tendsto (ballAvg v a) (𝓝[>] 0) (𝓝 (ballAvg v a 0)) :=
    (ballAvg_continuousAt_zero v hB a ha).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (ballAvg v a) (𝓝[>] 0) (𝓝 (ballAvg v a t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact ballAvg_const hD v hB a s t hs.1 hs.2.le hat
  have heq : ballAvg v a t = ballAvg v a 0 := tendsto_nhds_unique h2 h1
  rw [e7_ball_rescale v a t ht, vol_ball a t ht.le]
  show t ^ 3 * ballAvg v a t = _
  rw [heq, ballAvg_zero]
  ring

end KWSBM646

#print axioms KWSBM646.ballAvg_continuousAt_zero
#print axioms KWSBM646.ballAvg_const
#print axioms KWSBM646.solidBallMean_of_derivZero
