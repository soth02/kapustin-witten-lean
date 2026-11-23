import IntegralVariance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Actual moments on the fixed interval. Continuity discharges all integrability
requirements; nonnegativity is only required on the closed interval. -/
noncomputable section
open MeasureTheory Set
namespace KWIntervalVariance

def intervalMeasure : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)

/-- Continuous interval weights have three integrable moments. -/
theorem moment_integrability (w : ℝ → ℝ)
    (hc : ContinuousOn w (Icc (-1 : ℝ) 1)) :
    Integrable w intervalMeasure ∧
      Integrable (fun t => w t * t) intervalMeasure ∧
      Integrable (fun t => w t * t^2) intervalMeasure := by
  exact ⟨hc.integrableOn_Icc,
    (hc.mul continuousOn_id).integrableOn_Icc,
    (hc.mul (continuousOn_id.pow 2)).integrableOn_Icc⟩

/-- The integral variance inequality for a continuous nonnegative interval weight. -/
theorem interval_moment_variance (w : ℝ → ℝ)
    (hc : ContinuousOn w (Icc (-1 : ℝ) 1))
    (hw : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ w t) :
    0 ≤ KWIntegralVariance.moment0 intervalMeasure w *
      KWIntegralVariance.moment2 intervalMeasure w id -
      (KWIntegralVariance.moment1 intervalMeasure w id)^2 := by
  have hnonneg : ∀ᵐ t ∂intervalMeasure, 0 ≤ w t := by
    exact (ae_restrict_mem measurableSet_Icc).mono (fun t ht => hw t ht)
  obtain ⟨h0, h1, h2⟩ := moment_integrability w hc
  exact KWIntegralVariance.integral_moment_variance intervalMeasure w id hnonneg h0 h1 h2

/-- A weight positive on the interior has positive total mass. -/
theorem interval_moment0_pos (w : ℝ → ℝ)
    (hc : ContinuousOn w (Icc (-1 : ℝ) 1))
    (hp : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < w t) :
    0 < KWIntegralVariance.moment0 intervalMeasure w := by
  have h := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hc.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)) hp
    (by norm_num : (-1 : ℝ) < 1)
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc] at h
  exact h

/-- Interior positivity makes the continuous interval variance strictly positive. -/
theorem interval_moment_variance_positive (w : ℝ → ℝ)
    (hc : ContinuousOn w (Icc (-1 : ℝ) 1))
    (hw : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ w t)
    (hp : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < w t) :
    0 < KWIntegralVariance.moment0 intervalMeasure w *
      KWIntegralVariance.moment2 intervalMeasure w id -
      (KWIntegralVariance.moment1 intervalMeasure w id)^2 := by
  obtain ⟨h0, h1, h2⟩ := moment_integrability w hc
  have hquad : ∀ z : ℝ, 0 < KWIntegralVariance.moment0 intervalMeasure w * (z*z) +
      (-2 * KWIntegralVariance.moment1 intervalMeasure w id) * z +
      KWIntegralVariance.moment2 intervalMeasure w id := by
    intro z
    have hsq : 0 < ∫ t in (-1 : ℝ)..1, w t * (z-t)^2 := by
      apply intervalIntegral.integral_pos (by norm_num)
        (hc.mul ((continuousOn_const.sub continuousOn_id).pow 2))
      · intro t ht
        exact mul_nonneg (hw t ⟨le_of_lt ht.1, ht.2⟩) (sq_nonneg _)
      · by_cases hz : z = 0
        · refine ⟨(1/2 : ℝ), by norm_num, ?_⟩
          have hp' := hp (1/2) (by norm_num)
          rw [hz]
          exact mul_pos hp' (by norm_num)
        · refine ⟨0, by norm_num, ?_⟩
          have hp' := hp 0 (by norm_num)
          exact mul_pos hp' (sq_pos_of_ne_zero (by simpa using hz))
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc] at hsq
    have heq : (fun t : ℝ => w t * (z-t)^2) =
        (fun t => (z*z) * w t + (-2*z) * (w t*t) + w t*t^2) := by
      funext t
      ring
    change 0 < ∫ t, w t * (z-t)^2 ∂intervalMeasure at hsq
    rw [heq] at hsq
    have hsplit := integral_add ((h0.const_mul (z*z)).add (h1.const_mul (-2*z))) h2
    have hsplit' := integral_add (h0.const_mul (z*z)) (h1.const_mul (-2*z))
    dsimp only [Pi.add_apply] at hsplit hsplit'
    rw [hsplit, hsplit', integral_const_mul, integral_const_mul] at hsq
    dsimp only [KWIntegralVariance.moment0, KWIntegralVariance.moment1,
      KWIntegralVariance.moment2, id_eq]
    dsimp only [intervalMeasure] at h0 h1 h2
    change 0 < (z*z) * KWIntegralVariance.moment0 intervalMeasure w +
      (-2*z) * KWIntegralVariance.moment1 intervalMeasure w id +
      KWIntegralVariance.moment2 intervalMeasure w id at hsq
    dsimp only [KWIntegralVariance.moment0, KWIntegralVariance.moment1,
      KWIntegralVariance.moment2, id_eq] at hsq
    nlinarith [hsq]
  have hd := discrim_lt_zero (ne_of_gt (interval_moment0_pos w hc hp)) hquad
  unfold discrim at hd
  nlinarith

#print axioms moment_integrability
#print axioms interval_moment_variance
#print axioms interval_moment0_pos
#print axioms interval_moment_variance_positive
end KWIntervalVariance
