import A3LinearHolder
import A3OrdinaryPatchCutoff

/-! The localization uses the literal Euclidean balls of ClassicalLinearHolder.
The intermediate closed ball has radius 3/16, strictly between 1/8 and 1/4. -/
set_option autoImplicit false
noncomputable section
namespace KWHolderCutoffGeometry
open KWTargetPerturbation KWA3EuclideanCoordinates KWA3HeightForcingLp KWA3LinearHolder
open Set Metric
open scoped ContDiff

def euclideanNorm (p : Point) : ℝ := ‖(WithLp.equiv 2 Point).symm p‖
def middleClosedBall : Set Point := {p | euclideanNorm p ≤ (3/16:ℝ)}

theorem euclidean_norm_continuous : Continuous euclideanNorm :=
  (PiLp.continuous_equiv_symm 2 (fun _ : Fin 4 => ℝ)).norm

theorem coordinate_norm_le_euclidean (p : Point) : ‖p‖ ≤ euclideanNorm p :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg ((WithLp.equiv 2 Point).symm p))).mpr
    (fun i => PiLp.norm_apply_le ((WithLp.equiv 2 Point).symm p) i)

theorem normalized_ball_open : IsOpen normalizedBall := by
  change IsOpen {p : Point | ‖(WithLp.equiv 2 Point).symm (p-0)‖ < (1/4:ℝ)}
  simpa only [sub_zero] using isOpen_lt euclidean_norm_continuous continuous_const

theorem middle_closed_compact : IsCompact middleClosedBall := by
  apply (isCompact_closedBall (0:Point) (3/16)).of_isClosed_subset
  · exact isClosed_le euclidean_norm_continuous continuous_const
  · intro p hp
    simpa only [mem_closedBall,dist_zero_right] using (coordinate_norm_le_euclidean p).trans hp

theorem middle_subset_normalized : middleClosedBall ⊆ normalizedBall := by
  intro p hp
  change ‖(WithLp.equiv 2 Point).symm (p-0)‖ < (1/4:ℝ)
  simp only [sub_zero]
  exact lt_of_le_of_lt hp (by norm_num)

theorem inner_subset_middle : innerBall ⊆ middleClosedBall := by
  intro p hp
  change ‖(WithLp.equiv 2 Point).symm (p-0)‖ < (1/8:ℝ) at hp
  simp only [sub_zero] at hp
  exact hp.le.trans (by norm_num)

theorem exists_cutoff : ∃ chi : Point→ℝ,
    ContDiff ℝ (∞ : WithTop ℕ∞) chi ∧ HasCompactSupport chi ∧
    tsupport chi ⊆ normalizedBall ∧ (∀p∈innerBall,chi p=1) := by
  obtain ⟨chi,hchi,hcompact,hsupport,hone⟩ :=
    KWA3OrdinaryPatchCutoff.compact_smooth_cutoff middleClosedBall normalizedBall
      middle_closed_compact normalized_ball_open middle_subset_normalized
  exact ⟨chi,hchi,hcompact,hsupport,fun p hp => hone p (inner_subset_middle hp)⟩

end KWHolderCutoffGeometry
