/-
Packet 081, lane C -- existence probe ONLY.  Confirms (a) the pinned Mathlib
interval-integral objects quoted in AVERAGING.md resolve in the pinned environment and
(b) `KWPole066.Xi066 phi` is literally the application of a genuine continuous R-linear
map on `Fin 24 -> C`, namely the complex scalar multiple `Phase066 phi` of the
Banach-algebra exponential `NormedSpace.exp R (phi . Jc066)`.  No packet result is
proved here.

NOTE: `Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic` has NO olean anywhere in
the pinned environment, so `Function.Periodic.intervalIntegral_add_eq` is unavailable and
the window move must go through `integral_add_adjacent_intervals` (Basic.lean) instead.
-/
import ExpComparison066
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false

namespace ProbeC081

#check @intervalIntegral.integral_comp_add_right
#check @intervalIntegral.integral_add_adjacent_intervals
#check @intervalIntegral.integral_congr
#check @ContinuousLinearMap.intervalIntegral_comp_comm
#check @intervalIntegral.integral_const
#check @intervalIntegral.integral_smul
#check @Real.pi_pos

/-- The bundled continuous real-linear realisation of the frozen `Xi066`. -/
noncomputable def XiCLM081 (φ : ℝ) : (Fin 24 → ℂ) →L[ℝ] (Fin 24 → ℂ) :=
  KWPole066.Phase066 φ • (NormedSpace.exp ℝ (φ • KWPole066.Jc066))

theorem XiCLM081_apply (φ : ℝ) (z : Fin 24 → ℂ) :
    XiCLM081 φ z = KWPole066.Xi066 φ z := by
  have h : XiCLM081 φ z = KWPole066.Phase066 φ • (KWPole066.ExpU066 φ z) := rfl
  funext i
  rw [h]
  simp [KWPole066.Xi066, mul_comm]

end ProbeC081
