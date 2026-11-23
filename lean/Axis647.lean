import Chord647
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace KWCH647
open KWP7Ball459 KWHGrad609 KWSBM646

/-- Coordinate split along axis i: Space ≃ᵐ (Fin 2 → ℝ) × ℝ, the ℝ factor being coordinate i. -/
noncomputable def splitE (i : Fin 3) : Space ≃ᵐ (Fin 2 → ℝ) × ℝ :=
  (EuclideanSpace.measurableEquiv (Fin 3)).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).trans MeasurableEquiv.prodComm)

theorem splitE_mp (i : Fin 3) : MeasurePreserving (splitE i) volume volume :=
  (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).trans
    ((measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) i).trans
      (Measure.measurePreserving_swap))

theorem splitE_symm_apply (i : Fin 3) (z : Fin 2 → ℝ) (t : ℝ) (j : Fin 3) :
    (splitE i).symm (z, t) j = Fin.insertNth (α := fun _ => ℝ) i t z j := by
  rfl

theorem splitE_line (i : Fin 3) (z : Fin 2 → ℝ) (t : ℝ) :
    (splitE i).symm (z, t) = (splitE i).symm (z, 0) + t • axis i := by
  ext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simp [splitE_symm_apply, axis_apply]
  · simp [splitE_symm_apply, axis_apply, Fin.succAbove_ne]

theorem splitE_base (i : Fin 3) (z : Fin 2 → ℝ) : (splitE i).symm (z, 0) i = 0 := by
  simp [splitE_symm_apply]

/-- One-axis chord identity, proved (Fubini along axis i + chord_zero). -/
theorem axisIBP (i : Fin 3) : AxisIBP647 i := by
  intro g U hU hB hd hc
  have hFi : IntegrableOn (chordF i g) (Metric.ball (0 : Space) 1) :=
    ((chordF_cont i g U hB hd hc).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  set H := (Metric.ball (0 : Space) 1).indicator (chordF i g) with hH
  have hHi : Integrable H := (integrable_indicator_iff measurableSet_ball).2 hFi
  rw [← integral_indicator measurableSet_ball]
  have h1 := (splitE_mp i).integral_comp' (fun p => H ((splitE i).symm p))
  simp only [MeasurableEquiv.symm_apply_apply] at h1
  rw [← hH, h1]
  have hint : Integrable (fun p => H ((splitE i).symm p)) (volume : Measure ((Fin 2 → ℝ) × ℝ)) :=
    ((splitE_mp i).symm (splitE i)).integrable_comp_emb (splitE i).symm.measurableEmbedding |>.2 hHi
  have hint' : Integrable (fun p => H ((splitE i).symm p))
      ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure ℝ)) := hint
  rw [show (volume : Measure ((Fin 2 → ℝ) × ℝ)) = (volume : Measure (Fin 2 → ℝ)).prod volume from rfl,
    integral_prod _ hint']
  have hz : ∀ z : Fin 2 → ℝ, ∫ t : ℝ, H ((splitE i).symm (z, t)) = 0 := by
    intro z
    have hl : ∀ t : ℝ, H ((splitE i).symm (z, t)) = H ((splitE i).symm (z, 0) + t • axis i) :=
      fun t => by rw [← splitE_line]
    rw [integral_congr_ae (ae_of_all _ hl), hH]
    exact chord_zero i g U hU hB hd hc _ (splitE_base i z)
  simp [hz]

/-- ChordIBP646 with no binder. -/
theorem chordIBP646_proof : ChordIBP646 := by
  intro G U hU hB hd hc
  rw [integral_finset_sum]
  · exact Finset.sum_eq_zero (fun i _ => axisIBP i (G i) U hU hB (hd i) (hc i))
  · intro i _
    exact ((chordF_cont i (G i) U hB (hd i) (hc i)).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall

theorem solidBallMean578_proof : SolidBallMean578 := solidBallMean_of_chordIBP chordIBP646_proof

theorem harmonicGradient_proof : HarmonicGradientProp := harmonicGradient_of_chordIBP chordIBP646_proof

end KWCH647
