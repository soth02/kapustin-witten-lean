import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory

namespace DecayPos

theorem integral_cauchy_sq {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ s in a..b, f s * g s)^2 ≤
      (∫ s in a..b, (f s)^2) * (∫ s in a..b, (g s)^2) := by
  have hff : IntervalIntegrable (fun s => (f s)^2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hfg : IntervalIntegrable (fun s => f s*g s) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  have hgg : IntervalIntegrable (fun s => (g s)^2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hp (x : ℝ) : 0 ≤ (∫ s in a..b, (f s)^2) * (x*x) +
      (-2 * ∫ s in a..b, f s*g s) * x + (∫ s in a..b, (g s)^2) := by
    have hn : 0 ≤ ∫ s in a..b, (x*f s-g s)^2 :=
      intervalIntegral.integral_nonneg_of_forall hab
        (fun s => sq_nonneg (x * f s - g s))
    have he : (fun s => (x * f s - g s)^2) =
        (fun s => (x*x) * (f s)^2 - (2*x) * (f s*g s) + (g s)^2) := by
      funext s
      ring
    rw [he, intervalIntegral.integral_add
      ((hff.const_mul (x*x)).sub (hfg.const_mul (2*x))) hgg,
      intervalIntegral.integral_sub (hff.const_mul (x*x)) (hfg.const_mul (2*x)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hn
    nlinarith
  have hd := discrim_le_zero hp
  unfold discrim at hd
  nlinarith

end DecayPos
