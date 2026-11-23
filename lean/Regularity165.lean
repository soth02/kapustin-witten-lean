import Exchange165

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace PoissonInterior165

noncomputable def integralJet1 (x : E) : D1 :=
  ∫ w : PoissonC161.S, PoissonC161.sign ((w : E) 2) • jet1 x w ∂PoissonC161.area

noncomputable def integralJet2 (x : E) : D2 :=
  ∫ w : PoissonC161.S, PoissonC161.sign ((w : E) 2) • jet2 x w ∂PoissonC161.area

theorem weighted_continuousAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E → E → V)
    (hf : ∀ x w : E, x ≠ w → ContinuousAt (fun p : E × E => f p.1 p.2) (x, w))
    (x0 : E) (hx0 : ‖x0‖ < 1) :
    ContinuousAt (fun x => ∫ w : PoissonC161.S,
      PoissonC161.sign ((w : E) 2) • f x w ∂PoissonC161.area) x0 := by
  letI := finite_area
  obtain ⟨C, hC⟩ := local_compact_bound f hf x0 hx0
  have hr : 0 < (1 - ‖x0‖) / 2 := by linarith
  apply continuousAt_of_dominated (bound := fun _ => C)
  · filter_upwards [Metric.ball_mem_nhds x0 hr] with x hx
    exact weighted_measurable f hf x
      (closed_local_interior x0 x hx0 (Metric.ball_subset_closedBall hx))
  · filter_upwards [Metric.ball_mem_nhds x0 hr] with x hx
    exact Eventually.of_forall fun w => (weighted_norm_le (f x w) w).trans
      (hC x (Metric.ball_subset_closedBall hx) w)
  · exact integrable_const C
  · apply Eventually.of_forall
    intro w
    have hm : ContinuousAt (fun x : E => (x, (w : E))) x0 :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hc : ContinuousAt (fun x : E => f x w) x0 :=
      ContinuousAt.comp (f := fun x : E => (x, (w : E)))
        (g := fun p : E × E => f p.1 p.2)
        (hf x0 w (interior_ne_sphere x0 hx0 w)) hm
    exact continuousAt_const.smul hc

theorem integralJet2_continuous (x : E) (hx : ‖x‖ < 1) :
    ContinuousAt integralJet2 x := weighted_continuousAt jet2 jet2_joint_continuous x hx

theorem integralJet1_C1 : ContDiffOn ℝ 1 integralJet1 (Metric.ball (0 : E) 1) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (second_exchange x (by simpa using hx)).differentiableAt.differentiableWithinAt
  · intro h
    norm_num at h
  · have hc : ContDiffOn ℝ 0 integralJet2 (Metric.ball (0 : E) 1) :=
      contDiffOn_zero.mpr (fun x hx =>
        (integralJet2_continuous x (by simpa using hx)).continuousWithinAt)
    exact hc.congr fun x hx => (second_exchange x (by simpa using hx)).fderiv

theorem hUnit_C2 : ContDiffOn ℝ 2 hUnit (Metric.ball (0 : E) 1) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (first_exchange x (by simpa using hx)).differentiableAt.differentiableWithinAt
  · intro h
    norm_num at h
  · exact integralJet1_C1.congr fun x hx => (first_exchange x (by simpa using hx)).fderiv

theorem hUnit_second_fderiv (x : E) (hx : ‖x‖ < 1) :
    fderiv ℝ (fderiv ℝ hUnit) x = integralJet2 x := by
  have heq : fderiv ℝ hUnit =ᶠ[𝓝 x] integralJet1 := by
    have hxball : x ∈ Metric.ball (0 : E) 1 := by simpa using hx
    filter_upwards [Metric.isOpen_ball.mem_nhds hxball] with y hy
    exact (first_exchange y (by simpa using hy)).fderiv
  exact heq.fderiv_eq.trans (second_exchange x hx).fderiv

end PoissonInterior165
