import MomentVariance
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.QuadraticDiscriminant

/-! Actual integral moments for arbitrary measures. No positive-mass assumption,
physical derivative identification, or PDE comparison is used. -/
noncomputable section
open MeasureTheory
namespace KWIntegralVariance

variable {α : Type*} [MeasurableSpace α]

def moment0 (μ : Measure α) (w : α → ℝ) : ℝ := ∫ i, w i ∂μ
def moment1 (μ : Measure α) (w t : α → ℝ) : ℝ := ∫ i, w i * t i ∂μ
def moment2 (μ : Measure α) (w t : α → ℝ) : ℝ := ∫ i, w i * (t i)^2 ∂μ

/-- Weighted integral variance, including the zero-mass case. -/
theorem integral_moment_variance (μ : Measure α) (w t : α → ℝ)
    (hw : ∀ᵐ i ∂μ, 0 ≤ w i)
    (h0 : Integrable w μ) (h1 : Integrable (fun i => w i * t i) μ)
    (h2 : Integrable (fun i => w i * (t i)^2) μ) :
    0 ≤ moment0 μ w * moment2 μ w t - (moment1 μ w t)^2 := by
  have hquad : ∀ z : ℝ, 0 ≤ moment0 μ w * (z*z) +
      (-2 * moment1 μ w t) * z + moment2 μ w t := by
    intro z
    have hn : 0 ≤ ∫ i, (z*z) * w i + (-2*z) * (w i*t i) + w i*(t i)^2 ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [hw] with i hi
      have heq : (z*z) * w i + (-2*z) * (w i*t i) + w i*(t i)^2 =
          w i * (z-t i)^2 := by ring
      rw [heq]
      positivity
    have hi : Integrable (fun i => (z*z)*w i + (-2*z)*(w i*t i)) μ :=
      (h0.const_mul (z*z)).add (h1.const_mul (-2*z))
    rw [integral_add hi h2,
      integral_add (h0.const_mul (z*z)) (h1.const_mul (-2*z)),
      integral_const_mul, integral_const_mul] at hn
    dsimp only [moment0, moment1, moment2]
    nlinarith [hn]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith

/-- The polynomial pair determinant with actual integral moments. -/
theorem integral_moment_pair_nonnegative (μ : Measure α) (w t : α → ℝ)
    (hw : ∀ᵐ i ∂μ, 0 ≤ w i)
    (h0 : Integrable w μ) (h1 : Integrable (fun i => w i*t i) μ)
    (h2 : Integrable (fun i => w i*(t i)^2) μ) (r s y : ℝ) :
    0 ≤ KWMomentVariance.pairF r s y (moment0 μ w) (moment1 μ w t) (moment2 μ w t) *
      KWMomentVariance.pairFrs y (moment0 μ w) -
      KWMomentVariance.pairFr s y (moment0 μ w) (moment1 μ w t) *
      KWMomentVariance.pairFs r y (moment0 μ w) (moment1 μ w t) :=
  KWMomentVariance.pair_determinant_nonnegative r s y _ _ _
    (integral_moment_variance μ w t hw h0 h1 h2)

#print axioms integral_moment_variance
#print axioms integral_moment_pair_nonnegative
end KWIntegralVariance
