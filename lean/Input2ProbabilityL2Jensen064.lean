import Definitions608R277
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Input2ProbabilityL2Jensen064
open KWSeamm280 KWSzaHtail258

theorem probability_integral_sq_le (nu : Measure X3)
    [IsProbabilityMeasure nu] (F : X3 → CValue) (hF : MemLp F 2 nu) :
    Integrable F nu ∧
      ‖∫ y, F y ∂nu‖ₑ ^ (2 : ℕ) ≤
        ∫⁻ y, ‖F y‖ₑ ^ (2 : ℕ) ∂nu := by
  have hInt : Integrable F nu := hF.integrable (by norm_num)
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq nu
    Real.HolderConjugate.two_two hF.aestronglyMeasurable.enorm
    (aemeasurable_const : AEMeasurable (fun _ : X3 => (1 : ℝ≥0∞)) nu)
  have hMean : (∫⁻ y, ‖F y‖ₑ ∂nu) ≤
      (∫⁻ y, ‖F y‖ₑ ^ (2 : ℕ) ∂nu) ^ ((2 : ℝ)⁻¹) := by
    simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
      measure_univ, mul_one, ENNReal.rpow_two, one_pow, one_div] using hHolder
  refine ⟨hInt, ?_⟩
  calc
    ‖∫ y, F y ∂nu‖ₑ ^ (2 : ℕ) ≤
        ((∫⁻ y, ‖F y‖ₑ ^ (2 : ℕ) ∂nu) ^ ((2 : ℝ)⁻¹)) ^ (2 : ℕ) :=
      pow_le_pow_left' ((enorm_integral_le_lintegral_enorm F).trans hMean) 2
    _ = ∫⁻ y, ‖F y‖ₑ ^ (2 : ℕ) ∂nu :=
      ENNReal.rpow_inv_natCast_pow (by decide) _

end Input2ProbabilityL2Jensen064
