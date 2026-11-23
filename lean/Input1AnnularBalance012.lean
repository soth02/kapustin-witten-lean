import Input1AnnularLift012
import DivCompact656
import Mathlib.MeasureTheory.Function.LocallyIntegrable
set_option autoImplicit false
open MeasureTheory Input1AnnularTrace011
namespace Input1AnnularBalance012

theorem cutoff_integrable (chi : ℝ → ℝ) (H : E → ℝ)
    (hc : Continuous chi) (hs : Function.support chi ⊆ Set.Icc (1 : ℝ) 2)
    (hH : ∀ x : E, x ≠ 0 → ContinuousAt H x) :
    Integrable (fun x : E => (chi ‖x‖ / ‖x‖) * H x) := by
  have hz : ∀ x : E, ‖x‖ < 1 → (chi ‖x‖ / ‖x‖) * H x = 0 := by
    intro x hx
    rw [Input1AnnularLift012.chi_eq_zero_of_not_mem chi hs ‖x‖
      (fun h => (not_le.mpr hx) h.1)]
    simp
  have hcont : Continuous (fun x : E => (chi ‖x‖ / ‖x‖) * H x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst x
      apply continuousAt_const.congr_of_eventuallyEq
      have hb : Metric.ball (0 : E) 1 ∈ nhds (0 : E) :=
        Metric.isOpen_ball.mem_nhds (by simp)
      filter_upwards [hb] with y hy
      exact hz y (by simpa [Metric.mem_ball, dist_zero_right] using hy)
    · exact ((hc.continuousAt.comp continuous_norm.continuousAt).div
        continuous_norm.continuousAt (norm_ne_zero_iff.mpr hx)).mul (hH x hx)
  apply hcont.integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) 2) ?_
  intro x hx
  have hn : 2 < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  rw [Input1AnnularLift012.chi_eq_zero_of_not_mem chi hs ‖x‖
    (fun h => (not_le.mpr hn) h.2)]
  simp

theorem annular_integrated_balance
    (chi : ℝ → ℝ) (g : E → ℝ) (j : Fin 3)
    (hchi : ContDiff ℝ 1 chi) (hg : ContDiff ℝ 1 g)
    (hsupp : Function.support chi ⊆ Set.Icc (1 : ℝ) 2) :
    Integrable (fun x : E => (chi ‖x‖ / ‖x‖) *
      (fderiv ℝ g (radial x)) (tangent (radial x) j)) ∧
      Integrable (fun x : E => (chi ‖x‖ / ‖x‖) * (radial x) j * g (radial x)) ∧
      (∫ x : E, (chi ‖x‖ / ‖x‖) *
        (fderiv ℝ g (radial x)) (tangent (radial x) j)) =
      2 * (∫ x : E, (chi ‖x‖ / ‖x‖) * (radial x) j * g (radial x)) := by
  have hr : ∀ x : E, x ≠ 0 → ContinuousAt radial x := by
    intro x hx
    exact (radial_derivative x hx).continuousAt
  have ht : ∀ x : E, x ≠ 0 → ContinuousAt (fun y => tangent (radial y) j) x := by
    intro x hx
    exact continuousAt_const.sub
      (((EuclideanSpace.proj j : E →L[ℝ] ℝ).continuous.continuousAt.comp (hr x hx)).smul
        (hr x hx))
  have hA := cutoff_integrable chi
      (fun x => (fderiv ℝ g (radial x)) (tangent (radial x) j)) hchi.continuous hsupp
      (fun x hx => (hg.continuous_fderiv_apply le_rfl).continuousAt.comp
        ((hr x hx).prodMk (ht x hx)))
  have hB' := cutoff_integrable chi (fun x => (radial x) j * g (radial x))
      hchi.continuous hsupp (fun x hx =>
        ((EuclideanSpace.proj j : E →L[ℝ] ℝ).continuous.continuousAt.comp (hr x hx)).mul
          (hg.continuous.continuousAt.comp (hr x hx)))
  have hB : Integrable (fun x : E => (chi ‖x‖ / ‖x‖) * (radial x) j * g (radial x)) := by
    simpa only [mul_assoc] using hB'
  refine ⟨hA, hB, ?_⟩
  let F : E → E := fun y => (chi ‖y‖ * g (radial y)) • tangent (radial y) j
  obtain ⟨hF, hK⟩ := Input1AnnularLift012.annular_lift_c1_compact chi g j hchi hg hsupp
  have hdiv := DivCompact656.integral_divergence_compact_c1 F hF hK
  have hid : ∀ x : E, trace (fderiv ℝ F x) =
      (chi ‖x‖ / ‖x‖) * (fderiv ℝ g (radial x)) (tangent (radial x) j) -
        2 * ((chi ‖x‖ / ‖x‖) * (radial x) j * g (radial x)) := by
    intro x
    by_cases hx : x = 0
    · subst x
      have hev : F =ᶠ[nhds (0 : E)] (fun _ => (0 : E)) := by
        have hb : Metric.ball (0 : E) 1 ∈ nhds (0 : E) :=
          Metric.isOpen_ball.mem_nhds (by simp)
        filter_upwards [hb] with y hy
        exact Input1AnnularLift012.lift_eq_zero_of_norm_lt_one chi g j hsupp y
          (by simpa [Metric.mem_ball, dist_zero_right] using hy)
      rw [hev.fderiv_eq]
      simp [trace, axis]
    · have h := trace_lift chi g x j hx
        (hchi.differentiable le_rfl ‖x‖) (hg.differentiable le_rfl (radial x))
      change trace (fderiv ℝ F x) = _ at h
      rw [h]
      ring
  have hz : (∫ x : E,
      (chi ‖x‖ / ‖x‖) * (fderiv ℝ g (radial x)) (tangent (radial x) j) -
        2 * ((chi ‖x‖ / ‖x‖) * (radial x) j * g (radial x))) = 0 := by
    have heq := integral_congr_ae (μ := volume) (Filter.Eventually.of_forall hid)
    rw [← heq]
    simpa only [trace, axis] using hdiv
  rw [integral_sub hA (hB.const_mul 2), integral_const_mul] at hz
  exact sub_eq_zero.mp hz
end Input1AnnularBalance012
