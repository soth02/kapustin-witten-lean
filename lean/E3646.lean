import E4646

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace KWSBM646
open KWP7Ball459 KWHGrad609

/-- Named residual (592 E3 as a harmonicity-free calculus identity: Fubini over the three
coordinate chord families of the unit ball + chord_ftc with q(y) = (1 - ‖y‖^2)/2, summed).
NOT assumed except as an explicit binder. -/
noncomputable def ChordIBP646 : Prop :=
  ∀ (G : Fin 3 → Space → ℝ) (U : Set Space), IsOpen U → Metric.closedBall (0 : Space) 1 ⊆ U →
    (∀ i, DifferentiableOn ℝ (G i) U) →
    (∀ i, ContinuousOn (fun y => fderiv ℝ (G i) y (axis i)) U) →
    ∫ y in Metric.ball (0 : Space) 1,
      ∑ i : Fin 3, (-(y i) * G i y + (1 - ‖y‖ ^ 2) / 2 * fderiv ℝ (G i) y (axis i)) = 0

theorem decomp3 (y : Space) : y = y 0 • axis 0 + y 1 • axis 1 + y 2 • axis 2 := by
  ext j
  fin_cases j <;> simp [axis]

theorem fluxZero_of_chordIBP (hC : ChordIBP646) : FluxZero646 := by
  intro v hB a r hr har
  set U : Set Space := Metric.ball 0 ((1 - ‖a‖) / r) with hU
  have hR : 1 < (1 - ‖a‖) / r := by rw [lt_div_iff₀ hr]; linarith
  have hUin : ∀ y ∈ U, a + r • y ∈ Metric.ball (0 : Space) 1 := by
    intro y hy
    rw [hU, mem_ball_zero_iff, lt_div_iff₀ hr] at hy
    rw [mem_ball_zero_iff]
    calc ‖a + r • y‖ ≤ ‖a‖ + ‖r • y‖ := norm_add_le _ _
      _ = ‖a‖ + r * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      _ < 1 := by nlinarith
  have hcl : Metric.closedBall (0 : Space) 1 ⊆ U := Metric.closedBall_subset_ball hR
  have hD1 : ContDiffOn ℝ 1 (fun x => fderiv ℝ v x) (Metric.ball 0 1) :=
    hB.2.1.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (Metric.ball 0 1) :=
    hD1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  set G : Fin 3 → Space → ℝ := fun i y => fderiv ℝ v (a + r • y) (axis i) with hG
  have hGd : ∀ i, ∀ y ∈ U, HasFDerivAt (G i)
      (((fderiv ℝ (fderiv ℝ v) (a + r • y)).comp (r • ContinuousLinearMap.id ℝ Space)).flip
        (axis i)) y := by
    intro i y hy
    have hd : DifferentiableAt ℝ (fderiv ℝ v) (a + r • y) :=
      (hD1.differentiableOn (by norm_num)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hUin y hy))
    have haff : HasFDerivAt (fun y : Space => a + r • y) (r • ContinuousLinearMap.id ℝ Space) y :=
      ((ContinuousLinearMap.id ℝ Space).hasFDerivAt.const_smul r).const_add a
    have hc := hd.hasFDerivAt.comp y haff
    have h := hc.clm_apply (hasFDerivAt_const (axis i) y)
    simpa using h
  have hGval : ∀ i, ∀ y ∈ U, fderiv ℝ (G i) y (axis i) =
      r * fderiv ℝ (fderiv ℝ v) (a + r • y) (axis i) (axis i) := by
    intro i y hy
    rw [(hGd i y hy).fderiv]
    simp
  have hdiff : ∀ i, DifferentiableOn ℝ (G i) U := fun i y hy =>
    (hGd i y hy).differentiableAt.differentiableWithinAt
  have hcont : ∀ i, ContinuousOn (fun y => fderiv ℝ (G i) y (axis i)) U := by
    intro i
    have h1 : ContinuousOn (fun y : Space =>
        r * fderiv ℝ (fderiv ℝ v) (a + r • y) (axis i) (axis i)) U := by
      have hc : ContinuousOn (fun y : Space => fderiv ℝ (fderiv ℝ v) (a + r • y)) U :=
        hD2.comp (continuous_const.add (continuous_const.smul continuous_id)).continuousOn
          (fun y hy => hUin y hy)
      exact continuousOn_const.mul ((hc.clm_apply continuousOn_const).clm_apply continuousOn_const)
    exact h1.congr (fun y hy => hGval i y hy)
  have hmain := hC G U Metric.isOpen_ball hcl hdiff hcont
  have hpt : ∀ y ∈ Metric.ball (0 : Space) 1, fderiv ℝ v (a + r • y) y =
      -(∑ i : Fin 3, (-(y i) * G i y + (1 - ‖y‖ ^ 2) / 2 * fderiv ℝ (G i) y (axis i))) := by
    intro y hy
    have hyU : y ∈ U := hcl (Metric.ball_subset_closedBall hy)
    have hlap : lap v (a + r • y) = 0 := hB.2.2 _ (hUin y hyU)
    simp only [lap, Fin.sum_univ_three] at hlap
    have hsp := congrArg (fderiv ℝ v (a + r • y)) (decomp3 y)
    simp only [map_add, map_smul, smul_eq_mul] at hsp
    rw [Fin.sum_univ_three, hGval 0 y hyU, hGval 1 y hyU, hGval 2 y hyU]
    simp only [hG]
    linear_combination hsp + (r * ((1 - ‖y‖ ^ 2) / 2)) * hlap
  rw [setIntegral_congr_fun measurableSet_ball hpt, integral_neg, hmain, neg_zero]

theorem solidBallMean_of_chordIBP (hC : ChordIBP646) : SolidBallMean578 :=
  solidBallMean_of_fluxZero (fluxZero_of_chordIBP hC)

end KWSBM646

#print axioms KWSBM646.fluxZero_of_chordIBP
#print axioms KWSBM646.solidBallMean_of_chordIBP
