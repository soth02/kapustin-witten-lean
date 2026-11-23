import Final165

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter PoissonInterior165
open scoped Topology

namespace KWPoissonMassInterior293

/-- The density depends only on the sphere variable, not on the interior point. -/
theorem weighted_measurable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : PoissonC161.S → ℝ) (hbm : Measurable b)
    (f : E → E → V)
    (hf : ∀ x w : E, x ≠ w → ContinuousAt (fun p : E × E => f p.1 p.2) (x, w))
    (x : E) (hx : ‖x‖ < 1) :
    AEStronglyMeasurable (fun w : PoissonC161.S => b w • f x w) PoissonC161.area := by
  exact hbm.aestronglyMeasurable.smul (sphere_continuous f hf x hx).aestronglyMeasurable

theorem weighted_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : PoissonC161.S → ℝ) (hb : ∀ w, |b w| ≤ 1)
    (v : V) (w : PoissonC161.S) : ‖b w • v‖ ≤ ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg v) (hb w)

theorem weighted_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : PoissonC161.S → ℝ) (hbm : Measurable b) (hb : ∀ w, |b w| ≤ 1)
    (f : E → E → V)
    (hf : ∀ x w : E, x ≠ w → ContinuousAt (fun p : E × E => f p.1 p.2) (x, w))
    (x : E) (hx : ‖x‖ < 1) :
    Integrable (fun w : PoissonC161.S => b w • f x w) PoissonC161.area := by
  letI := finite_area
  obtain ⟨C, hC⟩ := local_compact_bound f hf x hx
  apply (integrable_const C).mono' (weighted_measurable b hbm f hf x hx)
  exact Eventually.of_forall fun w => (weighted_norm_le b hb (f x w) w).trans
    (hC x (Metric.mem_closedBall_self (by linarith)) w)

theorem weighted_exchange {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : PoissonC161.S → ℝ) (hbm : Measurable b) (hb : ∀ w, |b w| ≤ 1)
    (f : E → E → V) (df : E → E → E →L[ℝ] V)
    (hf : ∀ x w : E, x ≠ w → ContinuousAt (fun p : E × E => f p.1 p.2) (x, w))
    (hdf : ∀ x w : E, x ≠ w → ContinuousAt (fun p : E × E => df p.1 p.2) (x, w))
    (hd : ∀ x w : E, x ≠ w → HasFDerivAt (fun z => f z w) (df x w) x)
    (x0 : E) (hx0 : ‖x0‖ < 1) :
    HasFDerivAt (fun x => ∫ w : PoissonC161.S, b w • f x w ∂PoissonC161.area)
      (∫ w : PoissonC161.S, b w • df x0 w ∂PoissonC161.area) x0 := by
  letI := finite_area
  obtain ⟨C, hC⟩ := local_compact_bound df hdf x0 hx0
  have hr : 0 < (1 - ‖x0‖) / 2 := by linarith
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x (w : PoissonC161.S) => b w • df x w)
    (bound := fun _ => C) hr
  · filter_upwards [Metric.ball_mem_nhds x0 hr] with x hx
    exact weighted_measurable b hbm f hf x
      (closed_local_interior x0 x hx0 (Metric.ball_subset_closedBall hx))
  · exact weighted_integrable b hbm hb f hf x0 hx0
  · exact weighted_measurable b hbm df hdf x0 hx0
  · exact Eventually.of_forall fun w x hx => (weighted_norm_le b hb (df x w) w).trans
      (hC x (Metric.ball_subset_closedBall hx) w)
  · exact integrable_const C
  · exact Eventually.of_forall fun w x hx =>
      (hd x w (interior_ne_sphere x
        (closed_local_interior x0 x hx0 (Metric.ball_subset_closedBall hx)) w)).const_smul _

end KWPoissonMassInterior293
