import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal
namespace Input2SteklovContraction525

/-- Tonelli and translation invariance bound all overlapping forward windows.
The function is nonnegative extended-real data, so no integrability is assumed. -/
theorem window_mass_le (F : ℝ → ℝ≥0∞) (hF : Measurable F) (a c h : ℝ) :
    (∫⁻ R in Ioo a c, ∫⁻ s in Ioc 0 h, F (R+s)) ≤
      ENNReal.ofReal h * ∫⁻ t, F t := by
  calc
    (∫⁻ R in Ioo a c, ∫⁻ s in Ioc 0 h, F (R+s)) ≤
        ∫⁻ R, ∫⁻ s in Ioc 0 h, F (R+s) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ s in Ioc 0 h, ∫⁻ R, F (R+s) :=
      lintegral_lintegral_swap (hF.comp (measurable_fst.add measurable_snd)).aemeasurable
    _ = ∫⁻ _s in Ioc 0 h, ∫⁻ t, F t := by
      apply lintegral_congr
      intro s
      exact lintegral_add_right_eq_self F s
    _ = ENNReal.ofReal h * ∫⁻ t, F t := by
      simp [lintegral_const, Real.volume_Ioc, mul_comm]

end Input2SteklovContraction525
