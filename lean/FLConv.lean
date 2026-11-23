import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

set_option autoImplicit false
open MeasureTheory
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The literal input2/005/L7 consumer. Only the test at `s = 0` is used. -/
theorem ae_eq_zero_of_mollify_eq_zero {G : ℝ → E}
    (hG : MeasureTheory.LocallyIntegrable G)
    (h : ∀ κ : ℝ → ℝ, ContDiff ℝ ∞ κ → HasCompactSupport κ →
      ∀ s, (∫ t, κ (s - t) • G t) = 0) :
    ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), G t = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hG
  intro φ hφ hφc
  have hκ : ContDiff ℝ ∞ (fun t : ℝ => φ (-t)) := hφ.comp contDiff_neg
  have hκc : HasCompactSupport (fun t : ℝ => φ (-t)) :=
    hφc.comp_homeomorph (Homeomorph.neg ℝ)
  simpa only [zero_sub, neg_neg] using h (fun t : ℝ => φ (-t)) hκ hκc 0
