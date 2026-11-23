import Mean646

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace KWSBM646
open KWP7Ball459 KWHGrad609

/-- Named residual (592 E3 only: Fubini over chords + chord_ftc + lap v = 0): the radial
flux integral of the unit-ball rescaling vanishes. NOT assumed except as an explicit binder. -/
noncomputable def FluxZero646 : Prop :=
  ∀ (v : Space → ℝ), HarmonicBall v → ∀ (a : Space) (r : ℝ), 0 < r → ‖a‖ + r < 1 →
    ∫ y in Metric.ball (0 : Space) 1, fderiv ℝ v (a + r • y) y = 0

/-- 592 E4 (the literal dominated local-derivative theorem, all hypotheses discharged). -/
theorem e4_hasDerivAt (v : Space → ℝ) (hB : HarmonicBall v) (a : Space) (r : ℝ)
    (hr : 0 < r) (har : ‖a‖ + r < 1) :
    HasDerivAt (ballAvg v a)
      (∫ y in Metric.ball (0 : Space) 1, fderiv ℝ v (a + r • y) y) r := by
  haveI := instFin646
  set ε := (1 - ‖a‖ - r) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set ρ := ‖a‖ + r + ε with hρ
  have hρ1 : ρ < 1 := by rw [hρ, hε]; linarith
  have hρsub : Metric.closedBall (0 : Space) ρ ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball hρ1
  have hdiff : ContinuousOn (fderiv ℝ v) (Metric.ball 0 1) :=
    hB.2.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Space) ρ).exists_bound_of_continuousOn
    (hdiff.mono hρsub)
  have hmemρ : ∀ x ∈ Metric.ball r ε, ∀ y ∈ Metric.ball (0 : Space) 1,
      a + x • y ∈ Metric.closedBall (0 : Space) ρ := by
    intro x hx y hy
    rw [mem_closedBall_zero_iff]
    have hx' : |x| < r + ε := by
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have := abs_sub_abs_le_abs_sub x r
      rw [abs_of_pos hr] at this
      linarith
    have hy' : ‖y‖ ≤ 1 := (mem_ball_zero_iff.1 hy).le
    have h1 : |x| * ‖y‖ ≤ |x| * 1 := mul_le_mul_of_nonneg_left hy' (abs_nonneg x)
    calc ‖a + x • y‖ ≤ ‖a‖ + ‖x • y‖ := norm_add_le _ _
      _ = ‖a‖ + |x| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ρ := by rw [hρ]; linarith
  have hmem1 : ∀ x ∈ Metric.ball r ε, ∀ y ∈ Metric.ball (0 : Space) 1,
      a + x • y ∈ Metric.ball (0 : Space) 1 := fun x hx y hy => hρsub (hmemρ x hx y hy)
  have hrb : r ∈ Metric.ball r ε := Metric.mem_ball_self hε0
  have haff : ∀ x : ℝ, ContinuousOn (fun y : Space => a + x • y) (Metric.ball 0 1) := fun x =>
    (continuous_const.add (continuous_const.smul continuous_id)).continuousOn
  have hFcont : ∀ x ∈ Metric.ball r ε,
      ContinuousOn (fun y : Space => v (a + x • y)) (Metric.ball 0 1) := fun x hx =>
    hB.1.comp (haff x) (fun y hy => Metric.ball_subset_closedBall (hmem1 x hx y hy))
  have hF'cont : ContinuousOn (fun y : Space => fderiv ℝ v (a + r • y) y) (Metric.ball 0 1) :=
    ContinuousOn.clm_apply (hdiff.comp (haff r) (fun y hy => hmem1 r hrb y hy))
      continuousOn_id
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Metric.ball (0 : Space) 1))
    (F := fun x y => v (a + x • y)) (F' := fun x y => fderiv ℝ v (a + x • y) y)
    (bound := fun _ => K) (x₀ := r) hε0
    ?meas ?int ?meas' ?bd (integrable_const K) ?hd
  · exact key.2
  case meas =>
    filter_upwards [Metric.isOpen_ball.mem_nhds hrb] with x hx
    exact (hFcont x hx).aestronglyMeasurable measurableSet_ball
  case int =>
    have hc : ContinuousOn (fun y : Space => v (a + r • y)) (Metric.closedBall 0 1) := by
      refine hB.1.comp (continuous_const.add (continuous_const.smul continuous_id)).continuousOn ?_
      intro y hy
      refine Metric.ball_subset_closedBall (mem_ball_aux a y r (mem_closedBall_zero_iff.1 hy) ?_)
      rw [abs_of_pos hr]; linarith
    exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  case meas' =>
    exact hF'cont.aestronglyMeasurable measurableSet_ball
  case bd =>
    refine ae_restrict_of_forall_mem measurableSet_ball ?_
    intro y hy x hx
    have hy' : ‖y‖ ≤ 1 := (mem_ball_zero_iff.1 hy).le
    calc ‖fderiv ℝ v (a + x • y) y‖ ≤ ‖fderiv ℝ v (a + x • y)‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * 1 := mul_le_mul (hK _ (hmemρ x hx y hy)) hy' (norm_nonneg _)
          ((norm_nonneg _).trans (hK _ (hmemρ x hx y hy)))
      _ = K := mul_one K
  case hd =>
    refine ae_restrict_of_forall_mem measurableSet_ball ?_
    intro y hy x hx
    have hva : DifferentiableAt ℝ v (a + x • y) :=
      (hB.2.1.differentiableOn (by norm_num)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hmem1 x hx y hy))
    have hline : HasDerivAt (fun x : ℝ => a + x • y) y x := by
      simpa using ((hasDerivAt_id x).smul_const y).const_add a
    exact hva.hasFDerivAt.comp_hasDerivAt x hline

/-- E4 + E6 + E7: SolidBallMean578 from the named E3 residual FluxZero646. -/
theorem derivZero_of_fluxZero (hF : FluxZero646) : DerivZero646 := by
  intro v hB a r hr har
  have h := e4_hasDerivAt v hB a r hr har
  rwa [hF v hB a r hr har] at h

theorem solidBallMean_of_fluxZero (hF : FluxZero646) : SolidBallMean578 :=
  solidBallMean_of_derivZero (derivZero_of_fluxZero hF)

end KWSBM646

#print axioms KWSBM646.e4_hasDerivAt
#print axioms KWSBM646.solidBallMean_of_fluxZero
