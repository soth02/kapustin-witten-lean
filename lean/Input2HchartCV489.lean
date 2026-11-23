import Input2HchartJac489
import Input2HchartInjImage489
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Input2HchartCV489

theorem measurableSet_box :
    MeasurableSet {y : Fin 3 → ℝ | 0 < y 0 ∧ y 0 < 1 ∧ y 1 ^ 2 < 1 ∧ -Real.pi < y 2 ∧ y 2 < Real.pi} := by
  have h0 : Measurable (fun y : Fin 3 → ℝ => y 0) := measurable_pi_apply 0
  have h1 : Measurable (fun y : Fin 3 → ℝ => y 1 ^ 2) := (measurable_pi_apply 1).pow_const 2
  have h2 : Measurable (fun y : Fin 3 → ℝ => y 2) := measurable_pi_apply 2
  exact (measurableSet_lt measurable_const h0).inter ((measurableSet_lt h0 measurable_const).inter
    ((measurableSet_lt h1 measurable_const).inter
      ((measurableSet_lt measurable_const h2).inter (measurableSet_lt h2 measurable_const))))

theorem cut_null : volume {x : Fin 3 → ℝ | x 1 = 0 ∧ x 0 ≤ 0} = 0 := by
  let K : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker (LinearMap.proj 1)
  have hK : K ≠ ⊤ := by
    intro h
    have hm : (fun _ : Fin 3 => (1 : ℝ)) ∈ K := by rw [h]; trivial
    change (1 : ℝ) = 0 at hm
    norm_num at hm
  apply measure_mono_null (t := (K : Set (Fin 3 → ℝ))) _ (Measure.addHaar_submodule volume K hK)
  intro x hx
  exact hx.1

theorem ball_lintegral_cone_chart (G : (Fin 3 → ℝ) → ℝ≥0∞) :
    ∫⁻ x in {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1}, G x =
      ∫⁻ y in {y : Fin 3 → ℝ | 0 < y 0 ∧ y 0 < 1 ∧ y 1 ^ 2 < 1 ∧ -Real.pi < y 2 ∧ y 2 < Real.pi},
        ENNReal.ofReal (y 0 ^ 2) * G (![y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.cos (y 2),
          y 0 * Real.sqrt (1 - y 1 ^ 2) * Real.sin (y 2), y 0 * y 1]) := by
  obtain ⟨D, hD⟩ := Input2HchartJac489.cone_chart_hasFDerivWithinAt_det
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume)
    measurableSet_box (fun y hy => (hD y hy).1)
    Input2HchartInjImage489.cone_chart_injOn G
  rw [Input2HchartInjImage489.cone_chart_image] at hcv
  calc
    _ = ∫⁻ x in {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1 ∧ ¬ (x 1 = 0 ∧ x 0 ≤ 0)}, G x := by
      apply setLIntegral_congr
      filter_upwards [show ∀ᵐ x : Fin 3 → ℝ, x ∉ {x | x 1 = 0 ∧ x 0 ≤ 0} from
        (ae_iff.mpr (by simpa using cut_null))] with x hx
      change ¬ (x 1 = 0 ∧ x 0 ≤ 0) at hx
      change (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1) =
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1 ∧ ¬ (x 1 = 0 ∧ x 0 ≤ 0))
      exact propext (and_iff_left hx).symm
    _ = _ := hcv.trans (setLIntegral_congr_fun measurableSet_box
      (Filter.Eventually.of_forall (fun y hy => by rw [(hD y hy).2])))
end Input2HchartCV489
