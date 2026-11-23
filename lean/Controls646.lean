import E3646

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace KWSBM646
open KWP7Ball459 KWHGrad609

/-- C2 mutant: SolidBallMean578 with the volume factor dropped (edits the defining formula). -/
noncomputable def DropVol646 : Prop :=
  ∀ (v : Space → ℝ), HarmonicBall v → ∀ (a : Space) (t : ℝ), 0 < t → ‖a‖ + t < 1 →
    ∫ x in Metric.ball a t, v x = v a

theorem one_harmonic646 : HarmonicBall (fun _ : Space => (1 : ℝ)) := by
  refine ⟨continuousOn_const, contDiffOn_const, fun x _ => ?_⟩
  simp [lap]

theorem int_one646 (t : ℝ) (ht : 0 ≤ t) :
    ∫ x in Metric.ball (0 : Space) t, (1 : ℝ) = t ^ 3 * (volume (Metric.ball (0 : Space) 1)).toReal := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, vol_ball 0 t ht]

/-- C2 (premise-free): the dropped-volume mutant is false at the nonzero constant harmonic 1. -/
theorem dropVol_false : ¬ DropVol646 := by
  intro h
  have h1 := h (fun _ => 1) one_harmonic646 0 (1 / 2) (by norm_num) (by simp; norm_num)
  have h2 := h (fun _ => 1) one_harmonic646 0 (1 / 4) (by norm_num) (by simp; norm_num)
  simp only at h1 h2
  rw [int_one646 _ (by norm_num)] at h1 h2
  nlinarith

/-- C2 companion, premise-free: not (Target and Mutant). -/
theorem not_target_and_drop : ¬ (SolidBallMean578 ∧ DropVol646) := fun h => dropVol_false h.2

/-- Known member, unconditional: the target's identity at the constant witness 1. -/
theorem target_at_one (a : Space) (t : ℝ) (ht : 0 < t) :
    ∫ x in Metric.ball a t, (1 : ℝ) = (volume (Metric.ball a t)).toReal * 1 := by
  rw [setIntegral_const, smul_eq_mul, Measure.real]

/-- C3 (PREMISE-CONDITIONAL; labelled): the reduced target applied to the nonconstant
harmonic coordinate x0 on B(0,1/2). -/
theorem chordIBP_at_coord (hC : ChordIBP646) :
    ∫ x in Metric.ball (0 : Space) (1 / 2), coord x = 0 := by
  have h := solidBallMean_of_chordIBP hC coord coord_harmonic609 0 (1 / 2) (by norm_num)
    (by simp; norm_num)
  rw [h]; simp

/-- Conditional export (NOT harmonicGradient122): HarmonicGradientProp from the residual. -/
theorem harmonicGradient_of_chordIBP (hC : ChordIBP646) : HarmonicGradientProp :=
  hgrad_of_solidBallMean (solidBallMean_of_chordIBP hC)

/-- Satisfiability of the named premise's hypotheses at a known member (G = 0), and its
conclusion there (the integrand is identically 0). -/
theorem chordIBP_zero_instance :
    ∫ y in Metric.ball (0 : Space) 1,
      ∑ i : Fin 3, (-(y i) * (fun _ : Space => (0 : ℝ)) y +
        (1 - ‖y‖ ^ 2) / 2 * fderiv ℝ (fun _ : Space => (0 : ℝ)) y (axis i)) = 0 := by
  simp

end KWSBM646

#print axioms KWSBM646.dropVol_false
#print axioms KWSBM646.not_target_and_drop
#print axioms KWSBM646.target_at_one
#print axioms KWSBM646.chordIBP_at_coord
#print axioms KWSBM646.harmonicGradient_of_chordIBP
#print axioms KWSBM646.chordIBP_zero_instance
