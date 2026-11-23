import Domination165

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace PoissonInterior165

theorem sphere_continuous {V : Type*} [TopologicalSpace V] (f : E → E → V)
    (hf : ∀ x w : E, x ≠ w → ContinuousAt (fun p : E × E => f p.1 p.2) (x, w))
    (x : E) (hx : ‖x‖ < 1) : Continuous (fun w : PoissonC161.S => f x w) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  have hm : ContinuousAt (fun v : PoissonC161.S => (x, (v : E))) w :=
    (continuous_const.prodMk continuous_subtype_val).continuousAt
  exact ContinuousAt.comp (f := fun v : PoissonC161.S => (x, (v : E)))
    (g := fun p : E × E => f p.1 p.2) (hf x w (interior_ne_sphere x hx w)) hm

theorem weighted_measurable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E → E → V)
    (hf : ∀ x w : E, x ≠ w → ContinuousAt (fun p : E × E => f p.1 p.2) (x, w))
    (x : E) (hx : ‖x‖ < 1) :
    AEStronglyMeasurable (fun w : PoissonC161.S =>
      PoissonC161.sign ((w : E) 2) • f x w) PoissonC161.area := by
  have hg : Measurable (fun w : PoissonC161.S => PoissonC161.sign ((w : E) 2)) :=
    measurable_sign.comp
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val).measurable
  exact hg.aestronglyMeasurable.smul (sphere_continuous f hf x hx).aestronglyMeasurable

theorem weighted_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) (w : PoissonC161.S) : ‖PoissonC161.sign ((w : E) 2) • v‖ ≤ ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg v) (sign_bound _)

theorem weighted_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E → E → V)
    (hf : ∀ x w : E, x ≠ w → ContinuousAt (fun p : E × E => f p.1 p.2) (x, w))
    (x : E) (hx : ‖x‖ < 1) :
    Integrable (fun w : PoissonC161.S =>
      PoissonC161.sign ((w : E) 2) • f x w) PoissonC161.area := by
  letI := finite_area
  obtain ⟨C, hC⟩ := local_compact_bound f hf x hx
  apply (integrable_const C).mono' (weighted_measurable f hf x hx)
  exact Eventually.of_forall fun w => (weighted_norm_le (f x w) w).trans
    (hC x (Metric.mem_closedBall_self (by linarith)) w)

theorem weighted_exchange {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E → E → V) (df : E → E → E →L[ℝ] V)
    (hf : ∀ x w : E, x ≠ w → ContinuousAt (fun p : E × E => f p.1 p.2) (x, w))
    (hdf : ∀ x w : E, x ≠ w → ContinuousAt (fun p : E × E => df p.1 p.2) (x, w))
    (hd : ∀ x w : E, x ≠ w → HasFDerivAt (fun z => f z w) (df x w) x)
    (x0 : E) (hx0 : ‖x0‖ < 1) :
    HasFDerivAt (fun x => ∫ w : PoissonC161.S,
      PoissonC161.sign ((w : E) 2) • f x w ∂PoissonC161.area)
      (∫ w : PoissonC161.S, PoissonC161.sign ((w : E) 2) • df x0 w ∂PoissonC161.area) x0 := by
  letI := finite_area
  obtain ⟨C, hC⟩ := local_compact_bound df hdf x0 hx0
  have hr : 0 < (1 - ‖x0‖) / 2 := by linarith
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x (w : PoissonC161.S) => PoissonC161.sign ((w : E) 2) • df x w)
    (bound := fun _ => C) hr
  · filter_upwards [Metric.ball_mem_nhds x0 hr] with x hx
    exact weighted_measurable f hf x
      (closed_local_interior x0 x hx0 (Metric.ball_subset_closedBall hx))
  · exact weighted_integrable f hf x0 hx0
  · exact weighted_measurable df hdf x0 hx0
  · exact Eventually.of_forall fun w x hx => (weighted_norm_le (df x w) w).trans
      (hC x (Metric.ball_subset_closedBall hx) w)
  · exact integrable_const C
  · exact Eventually.of_forall fun w x hx =>
      (hd x w (interior_ne_sphere x
        (closed_local_interior x0 x hx0 (Metric.ball_subset_closedBall hx)) w)).const_smul _

theorem first_exchange (x : E) (hx : ‖x‖ < 1) :
    HasFDerivAt hUnit
      (∫ w : PoissonC161.S, PoissonC161.sign ((w : E) 2) • jet1 x w ∂PoissonC161.area) x := by
  have h := weighted_exchange kernel jet1
    (fun x w h => (kernel_joint_smooth x w h 2).continuousAt)
    (fun x w h => (jet1_joint_smooth x w h).continuousAt)
    (fun x w h => by
      have hk : ContDiffAt ℝ 2 (fun z : E => kernel z w) x :=
        ContDiffAt.comp (f := fun z : E => (z, w))
          (g := fun p : E × E => kernel p.1 p.2) x (kernel_joint_smooth x w h 2)
          (show ContDiffAt ℝ 2 (fun z : E => (z, w)) x from
            contDiffAt_id.prodMk contDiffAt_const)
      exact (hk.differentiableAt (by norm_num)).hasFDerivAt) x hx
  change HasFDerivAt (fun z => ∫ w : PoissonC161.S,
    PoissonC161.areaKernel z w * PoissonC161.sign ((w : E) 2) ∂PoissonC161.area) _ x
  simpa only [kernel, PoissonC161.areaKernel, smul_eq_mul, mul_comm] using h

theorem second_exchange (x : E) (hx : ‖x‖ < 1) :
    HasFDerivAt (fun z => ∫ w : PoissonC161.S,
      PoissonC161.sign ((w : E) 2) • jet1 z w ∂PoissonC161.area)
      (∫ w : PoissonC161.S, PoissonC161.sign ((w : E) 2) • jet2 x w ∂PoissonC161.area) x := by
  exact weighted_exchange jet1 jet2
    (fun x w h => (jet1_joint_smooth x w h).continuousAt)
    jet2_joint_continuous
    (fun x w h => by
      have hk : ContDiffAt ℝ 1 (fun z : E => jet1 z w) x :=
        ContDiffAt.comp (f := fun z : E => (z, w))
          (g := fun p : E × E => jet1 p.1 p.2) x (jet1_joint_smooth x w h)
          (show ContDiffAt ℝ 1 (fun z : E => (z, w)) x from
            contDiffAt_id.prodMk contDiffAt_const)
      exact (hk.differentiableAt le_rfl).hasFDerivAt) x hx

end PoissonInterior165
