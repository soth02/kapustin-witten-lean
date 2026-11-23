import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.LinearMap

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped Real ComplexInnerProductSpace
open MeasureTheory Set

namespace CircleComplete

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem scalar_zero_at_zero (f : ℝ → ℂ) (hc : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi))
    (hz : ∀ k : ℤ, (∫ s in (0 : ℝ)..2 * Real.pi,
      Complex.exp (-(k : ℂ) * Complex.I * s) * f s) = 0) : f 0 = 0 := by
  let g : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIco (2 * Real.pi) 0 f,
      AddCircle.liftIco_zero_continuous (by simpa using (hp 0).symm) hc.continuousOn⟩
  have hg (k : ℤ) : fourierCoeff g k = 0 := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [zero_add]
    have he : (∫ s in (0 : ℝ)..2 * Real.pi,
        fourier (-k) (s : AddCircle (2 * Real.pi)) • g s) =
        ∫ s in (0 : ℝ)..2 * Real.pi,
          Complex.exp (-(k : ℂ) * Complex.I * s) * f s := by
      simp only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      change fourier (-k) (s : AddCircle (2 * Real.pi)) *
        AddCircle.liftIco (2 * Real.pi) 0 f s = _
      rw [AddCircle.liftIco_zero_coe_apply ⟨hs.1.le, hs.2⟩, fourier_coe_apply]
      congr 2
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      <;> ring
    rw [he, hz, smul_zero]
  have hs : Summable (fourierCoeff g) := by
    simpa only [show fourierCoeff g = 0 from funext hg] using
      (summable_zero : Summable (0 : ℤ → ℂ))
  have hv := has_pointwise_sum_fourier_series_of_summable hs (0 : AddCircle (2 * Real.pi))
  simp only [hg, zero_smul] at hv
  have hval : g 0 = 0 := hv.unique hasSum_zero
  simpa only [g, ContinuousMap.coe_mk,
    ← AddCircle.coe_zero, AddCircle.liftIco_zero_coe_apply
      (show (0 : ℝ) ∈ Ico 0 (2 * Real.pi) from ⟨le_rfl, by positivity⟩)] using hval

end CircleComplete
