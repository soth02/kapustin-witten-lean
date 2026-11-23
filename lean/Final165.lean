import Harmonic165

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace PoissonInterior165

noncomputable def traceOp : D2 →L[ℝ] ℝ :=
  ∑ i : Fin 3, (ContinuousLinearMap.apply ℝ ℝ (KWP7Ball459.axis i)).comp
    (ContinuousLinearMap.apply ℝ D1 (KWP7Ball459.axis i))

theorem traceOp_apply (T : D2) :
    traceOp T = ∑ i : Fin 3, T (KWP7Ball459.axis i) (KWP7Ball459.axis i) := by
  simp [traceOp]

theorem hUnit_harmonic (x : E) (hx : ‖x‖ < 1) : KWP7Ball459.lap hUnit x = 0 := by
  have hi := weighted_integrable jet2 jet2_joint_continuous x hx
  have hz (w : PoissonC161.S) : traceOp (jet2 x w) = 0 := by
    rw [traceOp_apply]
    exact kernel_lap_zero x w (interior_ne_sphere x hx w)
  change (∑ i : Fin 3, (fderiv ℝ (fderiv ℝ hUnit) x)
    (KWP7Ball459.axis i) (KWP7Ball459.axis i)) = 0
  rw [hUnit_second_fderiv x hx, ← traceOp_apply]
  unfold integralJet2
  have hc : (∫ w : PoissonC161.S,
      traceOp (PoissonC161.sign ((w : E) 2) • jet2 x w) ∂PoissonC161.area) =
      traceOp (∫ w : PoissonC161.S,
        PoissonC161.sign ((w : E) 2) • jet2 x w ∂PoissonC161.area) :=
    ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (E := D2) (F := ℝ) traceOp hi
  rw [← hc]
  apply integral_eq_zero_of_ae
  exact Filter.Eventually.of_forall fun w => by simp [hz w]

theorem hUnit_interior :
    ContDiffOn ℝ 2 hUnit (Metric.ball (0 : PoissonC161.E) 1) ∧
      ∀ x ∈ Metric.ball (0 : PoissonC161.E) 1, KWP7Ball459.lap hUnit x = 0 :=
  ⟨hUnit_C2, fun x hx => hUnit_harmonic x (by simpa using hx)⟩

end PoissonInterior165
