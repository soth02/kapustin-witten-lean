import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

open MeasureTheory

namespace Input2PoleShell427

theorem pole_shell_change_of_variables {F : Type} [NormedAddCommGroup F] (v : ℝ → F) {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (hv : ContinuousOn v (Set.Ioo 0 1)) :
    ∫ b in (Real.sqrt (1 - R ^ 2))..(Real.sqrt (1 - R ^ 2 / 4)), b * ‖v b‖ ^ 2 =
      ∫ r in (R / 2)..R, r * ‖v (Real.sqrt (1 - r ^ 2))‖ ^ 2 := by
  have hRR : R / 2 ≤ R := by linarith
  have huIcc : Set.uIcc (R / 2) R = Set.Icc (R / 2) R := Set.uIcc_of_le hRR
  -- `1 - r ^ 2 ≥ 1 - R ^ 2 > 0` on the closed interval
  have hpos : ∀ r ∈ Set.Icc (R / 2) R, 0 < 1 - r ^ 2 := by
    intro r hr
    have h1 : 0 ≤ r := by linarith [hr.1]
    have h2 : r ≤ R := hr.2
    nlinarith
  have hsqrt_pos : ∀ r ∈ Set.Icc (R / 2) R, 0 < Real.sqrt (1 - r ^ 2) := fun r hr =>
    Real.sqrt_pos.mpr (hpos r hr)
  -- (1) derivative of `f r = √(1 - r ^ 2)` is `-r / √(1 - r ^ 2)`
  have hderiv : ∀ r ∈ Set.uIcc (R / 2) R,
      HasDerivAt (fun r : ℝ => Real.sqrt (1 - r ^ 2)) (-r / Real.sqrt (1 - r ^ 2)) r := by
    intro r hr
    rw [huIcc] at hr
    have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-((2 : ℕ) * r ^ (2 - 1))) r :=
      (hasDerivAt_pow 2 r).const_sub 1
    have h2 := h1.sqrt (hpos r hr).ne'
    have hne := (hsqrt_pos r hr).ne'
    convert h2 using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun r : ℝ => -r / Real.sqrt (1 - r ^ 2)) (Set.uIcc (R / 2) R) := by
    apply ContinuousOn.div
    · exact continuous_neg.continuousOn
    · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
    · intro r hr
      rw [huIcc] at hr
      exact (hsqrt_pos r hr).ne'
  -- (2) the image of the interval lies in `Ioo 0 1`, where `v` is continuous
  have himage : (fun r : ℝ => Real.sqrt (1 - r ^ 2)) '' Set.uIcc (R / 2) R ⊆ Set.Ioo 0 1 := by
    rintro _ ⟨r, hr, rfl⟩
    rw [huIcc] at hr
    refine ⟨hsqrt_pos r hr, ?_⟩
    have hr0 : 0 < r := by linarith [hr.1]
    calc Real.sqrt (1 - r ^ 2) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (hpos r hr).le (by nlinarith)
      _ = 1 := Real.sqrt_one
  have hgcont : ContinuousOn (fun x : ℝ => x * ‖v x‖ ^ 2)
      ((fun r : ℝ => Real.sqrt (1 - r ^ 2)) '' Set.uIcc (R / 2) R) :=
    (continuousOn_id.mul ((hv.norm.pow 2))).mono himage
  -- (3) the substitution lemma
  have key := intervalIntegral.integral_comp_mul_deriv' hderiv hcont hgcont
  have hcongr : (∫ x in (R / 2)..R, ((fun x : ℝ => x * ‖v x‖ ^ 2) ∘
        (fun r : ℝ => Real.sqrt (1 - r ^ 2))) x * (-x / Real.sqrt (1 - x ^ 2))) =
      ∫ x in (R / 2)..R, -(x * ‖v (Real.sqrt (1 - x ^ 2))‖ ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [huIcc] at hx
    have hne := (hsqrt_pos x hx).ne'
    simp only [Function.comp]
    field_simp
    ring
  rw [hcongr, intervalIntegral.integral_neg] at key
  have h4 : (1 : ℝ) - (R / 2) ^ 2 = 1 - R ^ 2 / 4 := by ring
  simp only [h4] at key
  rw [intervalIntegral.integral_symm, ← key, neg_neg]

end Input2PoleShell427
