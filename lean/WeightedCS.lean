import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory

namespace WZMollifyL2

/-- Weighted Cauchy--Schwarz obtained from the discriminant of an integrated square.
This scalar estimate makes no convolution or global regularity assertion. -/
theorem weighted_cauchy_schwarz {w f : ℝ → ℝ}
    (hw0 : ∀ t, 0 ≤ w t) (hw : Integrable w)
    (hwf : Integrable (fun t => w t * f t))
    (hwf2 : Integrable (fun t => w t * f t ^ 2)) :
    (∫ t, w t * f t) ^ 2 ≤ (∫ t, w t) * (∫ t, w t * f t ^ 2) := by
  have hquad : ∀ x : ℝ, 0 ≤ (∫ t, w t) * (x * x) +
      (-2 * ∫ t, w t * f t) * x + (∫ t, w t * f t ^ 2) := by
    intro x
    have hnonneg : 0 ≤ ∫ t, w t * (x - f t) ^ 2 :=
      integral_nonneg (fun t => mul_nonneg (hw0 t) (sq_nonneg _))
    have heq : (fun t => w t * (x - f t) ^ 2) =
        (fun t => w t * (x * x) + (w t * f t) * (-2 * x) + w t * f t ^ 2) := by
      funext t
      ring
    rw [heq, integral_add (f := fun t => w t * (x * x) + w t * f t * (-2 * x))
        (g := fun t => w t * f t ^ 2) ((hw.mul_const _).add (hwf.mul_const _)) hwf2,
      integral_add (f := fun t => w t * (x * x))
        (g := fun t => w t * f t * (-2 * x)) (hw.mul_const _) (hwf.mul_const _), integral_mul_const,
      integral_mul_const] at hnonneg
    nlinarith [hnonneg]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith

end WZMollifyL2
