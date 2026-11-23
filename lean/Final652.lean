import Disc652
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set
namespace KWNewtonCutoff652
open KWP7Ball459

theorem volBall : KWNewtonCutoff635.VolBallProp := KWVolume652.ball_volume.le

theorem clause_a (f : Space → ℝ) (M0 M2 : ℝ) (hd : BallData f 0 1 M0 M2) :
    DifferentiableAt ℝ (newton f) 0 := KWNewtonCutoff635.clause_a f M0 M2 hd

theorem clause_b_continuity (f : Space → ℝ) (M0 M2 : ℝ) (hd : BallData f 0 1 M0 M2) :
    ContinuousOn (fun x => f x - newton f x) (closedBall (0 : Space) 1) :=
  KWNewtonCutoff618.clause_b_continuity f M0 M2 hd

theorem clause_d (f : Space → ℝ) (M0 M2 : ℝ) (hd : BallData f 0 1 M0 M2) :
    ‖fderiv ℝ (newton f) 0‖ ≤ M2 := KWNewtonCutoff635.clause_d volBall f M0 M2 hd

theorem owned_clauses (f : Space → ℝ) (M0 M2 : ℝ) (hd : BallData f 0 1 M0 M2) :
    DifferentiableAt ℝ (newton f) 0 ∧
    ContinuousOn (fun x => f x - newton f x) (closedBall (0 : Space) 1) ∧
    ‖fderiv ℝ (newton f) 0‖ ≤ M2 :=
  ⟨clause_a f M0 M2 hd, clause_b_continuity f M0 M2 hd, clause_d f M0 M2 hd⟩

theorem sphere_mass : (volume : Measure Space).toSphere.real univ = 4*Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, KWVolume652.ball_volume]
  norm_num
  ring

end KWNewtonCutoff652
