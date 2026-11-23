import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace Input2L2Bridge581

/-- Real arithmetic step: for `t ≥ 0`, `(t ^ (1/2 : ℝ)) ^ 2 = t`. -/
theorem rpow_inv_two_sq {t : ℝ} (ht : 0 ≤ t) : (t ^ ((2 : ℝ)⁻¹)) ^ 2 = t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
  norm_num

theorem norm_sq_toLp_sub_eq_integral {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {u v : α → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ‖hu.toLp u - hv.toLp v‖ ^ 2 = ∫ x, ‖u x - v x‖ ^ 2 ∂μ := by
  have hI : 0 ≤ ∫ x, ‖u x - v x‖ ^ 2 ∂μ := integral_nonneg fun x => by positivity
  rw [← MemLp.toLp_sub hu hv, Lp.norm_toLp,
    MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top (hu.sub hv)]
  simp only [ENNReal.toReal_ofNat, Pi.sub_apply, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hI _)]
  exact rpow_inv_two_sq hI

theorem norm_sq_toLp_sub_eq_lintegral {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {u v : α → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ‖hu.toLp u - hv.toLp v‖ ^ 2 = (∫⁻ x, ENNReal.ofReal (‖u x - v x‖ ^ 2) ∂μ).toReal := by
  rw [norm_sq_toLp_sub_eq_integral hu hv]
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => by positivity)
    ((hu.sub hv).aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable

end Input2L2Bridge581
