import KWWeightedExchange293

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter PoissonInterior165
open scoped Topology BigOperators

namespace KWPoissonMassInterior293

noncomputable def weightedIntegral (b : PoissonC161.S → ℝ) (x : E) : ℝ :=
  ∫ w : PoissonC161.S, b w • PoissonC161.areaKernel x w ∂PoissonC161.area

noncomputable def integralJet1 (b : PoissonC161.S → ℝ) (x : E) : D1 :=
  ∫ w : PoissonC161.S, b w • jet1 x w ∂PoissonC161.area

noncomputable def integralJet2 (b : PoissonC161.S → ℝ) (x : E) : D2 :=
  ∫ w : PoissonC161.S, b w • jet2 x w ∂PoissonC161.area

theorem first_exchange (b : PoissonC161.S → ℝ) (hbm : Measurable b)
    (hb : ∀ w, |b w| ≤ 1) (x : E) (hx : ‖x‖ < 1) :
    HasFDerivAt (weightedIntegral b) (integralJet1 b x) x := by
  have h := weighted_exchange b hbm hb kernel jet1
    (fun x w h => (kernel_joint_smooth x w h 2).continuousAt)
    (fun x w h => (jet1_joint_smooth x w h).continuousAt)
    (fun x w h => by
      have hk : ContDiffAt ℝ 2 (fun z : E => kernel z w) x :=
        ContDiffAt.comp (f := fun z : E => (z, w))
          (g := fun p : E × E => kernel p.1 p.2) x (kernel_joint_smooth x w h 2)
          (show ContDiffAt ℝ 2 (fun z : E => (z, w)) x from
            contDiffAt_id.prodMk contDiffAt_const)
      exact (hk.differentiableAt (by norm_num)).hasFDerivAt) x hx
  simpa only [weightedIntegral, integralJet1, kernel, PoissonC161.areaKernel] using h

theorem second_exchange (b : PoissonC161.S → ℝ) (hbm : Measurable b)
    (hb : ∀ w, |b w| ≤ 1) (x : E) (hx : ‖x‖ < 1) :
    HasFDerivAt (integralJet1 b) (integralJet2 b x) x := by
  exact weighted_exchange b hbm hb jet1 jet2
    (fun x w h => (jet1_joint_smooth x w h).continuousAt)
    jet2_joint_continuous
    (fun x w h => by
      have hk : ContDiffAt ℝ 1 (fun z : E => jet1 z w) x :=
        ContDiffAt.comp (f := fun z : E => (z, w))
          (g := fun p : E × E => jet1 p.1 p.2) x (jet1_joint_smooth x w h)
          (show ContDiffAt ℝ 1 (fun z : E => (z, w)) x from
            contDiffAt_id.prodMk contDiffAt_const)
      exact (hk.differentiableAt le_rfl).hasFDerivAt) x hx

theorem weighted_continuousAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : PoissonC161.S → ℝ) (hbm : Measurable b) (hb : ∀ w, |b w| ≤ 1)
    (f : E → E → V)
    (hf : ∀ x w : E, x ≠ w → ContinuousAt (fun p : E × E => f p.1 p.2) (x, w))
    (x0 : E) (hx0 : ‖x0‖ < 1) :
    ContinuousAt (fun x => ∫ w : PoissonC161.S, b w • f x w ∂PoissonC161.area) x0 := by
  letI := finite_area
  obtain ⟨C, hC⟩ := local_compact_bound f hf x0 hx0
  have hr : 0 < (1 - ‖x0‖) / 2 := by linarith
  apply continuousAt_of_dominated (bound := fun _ => C)
  · filter_upwards [Metric.ball_mem_nhds x0 hr] with x hx
    exact weighted_measurable b hbm f hf x
      (closed_local_interior x0 x hx0 (Metric.ball_subset_closedBall hx))
  · filter_upwards [Metric.ball_mem_nhds x0 hr] with x hx
    exact Eventually.of_forall fun w => (weighted_norm_le b hb (f x w) w).trans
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

theorem integralJet2_continuous (b : PoissonC161.S → ℝ) (hbm : Measurable b)
    (hb : ∀ w, |b w| ≤ 1) (x : E) (hx : ‖x‖ < 1) :
    ContinuousAt (integralJet2 b) x :=
  weighted_continuousAt b hbm hb jet2 jet2_joint_continuous x hx

theorem integralJet1_C1 (b : PoissonC161.S → ℝ) (hbm : Measurable b)
    (hb : ∀ w, |b w| ≤ 1) :
    ContDiffOn ℝ 1 (integralJet1 b) (Metric.ball (0 : E) 1) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (second_exchange b hbm hb x (by simpa using hx)).differentiableAt.differentiableWithinAt
  · intro h
    norm_num at h
  · have hc : ContDiffOn ℝ 0 (integralJet2 b) (Metric.ball (0 : E) 1) :=
      contDiffOn_zero.mpr (fun x hx =>
        (integralJet2_continuous b hbm hb x (by simpa using hx)).continuousWithinAt)
    exact hc.congr fun x hx => (second_exchange b hbm hb x (by simpa using hx)).fderiv

theorem weighted_C2 (b : PoissonC161.S → ℝ) (hbm : Measurable b)
    (hb : ∀ w, |b w| ≤ 1) :
    ContDiffOn ℝ 2 (weightedIntegral b) (Metric.ball (0 : E) 1) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (first_exchange b hbm hb x (by simpa using hx)).differentiableAt.differentiableWithinAt
  · intro h
    norm_num at h
  · exact (integralJet1_C1 b hbm hb).congr fun x hx =>
      (first_exchange b hbm hb x (by simpa using hx)).fderiv

theorem weighted_second_fderiv (b : PoissonC161.S → ℝ) (hbm : Measurable b)
    (hb : ∀ w, |b w| ≤ 1) (x : E) (hx : ‖x‖ < 1) :
    fderiv ℝ (fderiv ℝ (weightedIntegral b)) x = integralJet2 b x := by
  have heq : fderiv ℝ (weightedIntegral b) =ᶠ[𝓝 x] integralJet1 b := by
    have hxball : x ∈ Metric.ball (0 : E) 1 := by simpa using hx
    filter_upwards [Metric.isOpen_ball.mem_nhds hxball] with y hy
    exact (first_exchange b hbm hb y (by simpa using hy)).fderiv
  exact heq.fderiv_eq.trans (second_exchange b hbm hb x hx).fderiv

theorem weighted_harmonic (b : PoissonC161.S → ℝ) (hbm : Measurable b)
    (hb : ∀ w, |b w| ≤ 1) (x : E) (hx : ‖x‖ < 1) :
    KWP7Ball459.lap (weightedIntegral b) x = 0 := by
  have hi := weighted_integrable b hbm hb jet2 jet2_joint_continuous x hx
  have hz (w : PoissonC161.S) : traceOp (jet2 x w) = 0 := by
    rw [traceOp_apply]
    exact kernel_lap_zero x w (interior_ne_sphere x hx w)
  change (∑ i : Fin 3, (fderiv ℝ (fderiv ℝ (weightedIntegral b)) x)
    (KWP7Ball459.axis i) (KWP7Ball459.axis i)) = 0
  rw [weighted_second_fderiv b hbm hb x hx, ← traceOp_apply]
  unfold integralJet2
  have hc : (∫ w : PoissonC161.S, traceOp (b w • jet2 x w) ∂PoissonC161.area) =
      traceOp (∫ w : PoissonC161.S, b w • jet2 x w ∂PoissonC161.area) :=
    ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (E := D2) (F := ℝ) traceOp hi
  rw [← hc]
  apply integral_eq_zero_of_ae
  exact Filter.Eventually.of_forall fun w => by simp [hz w]

theorem weighted_interior (b : PoissonC161.S → ℝ) (hbm : Measurable b)
    (hb : ∀ w, |b w| ≤ 1) :
    ContDiffOn ℝ 2 (weightedIntegral b) (Metric.ball (0 : PoissonC161.E) 1) ∧
      ∀ x ∈ Metric.ball (0 : PoissonC161.E) 1,
        KWP7Ball459.lap (weightedIntegral b) x = 0 :=
  ⟨weighted_C2 b hbm hb, fun x hx => weighted_harmonic b hbm hb x (by simpa using hx)⟩

/-- U1: the literal mass function, with no analytic premise. -/
theorem mass_interior :
    ContDiffOn ℝ 2 (fun x : PoissonC161.E =>
      ∫ w : PoissonC161.S, PoissonC161.areaKernel x w ∂PoissonC161.area)
      (Metric.ball (0 : PoissonC161.E) 1) ∧
    ∀ x ∈ Metric.ball (0 : PoissonC161.E) 1,
      KWP7Ball459.lap (fun x =>
        ∫ w : PoissonC161.S, PoissonC161.areaKernel x w ∂PoissonC161.area) x = 0 := by
  have hf : weightedIntegral (fun _ => 1) = (fun x : PoissonC161.E =>
      ∫ w : PoissonC161.S, PoissonC161.areaKernel x w ∂PoissonC161.area) := by
    funext x
    simp only [weightedIntegral, one_smul]
  have h := weighted_interior (fun _ => 1) measurable_const (fun _ => by norm_num)
  rw [hf] at h
  exact h

end KWPoissonMassInterior293
