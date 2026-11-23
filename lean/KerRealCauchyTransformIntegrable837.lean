import KerRealLocal820KernelIntegral835
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Group.Bounded
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff
namespace KerRealCauchyTransformIntegrable837

/-- Only continuity on the cylinder is needed for a fixed-height slice. -/
theorem continuous_slice (J : Set ℝ) (q : ℂ × ℝ → ℂ)
    (hq : ContinuousOn q {u : ℂ × ℝ | u.2 ∈ J})
    (t : ℝ) (ht : t ∈ J) : Continuous (fun w : ℂ => q (w,t)) := by
  apply continuous_iff_continuousOn_univ.mpr
  exact hq.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ _ => ht)

/-- Compactness supplies a bound; no bound on q is an added hypothesis. -/
theorem bounded_slice (q : ℂ × ℝ → ℂ) (A t : ℝ)
    (hc : Continuous (fun w : ℂ => q (w,t)))
    (hs : ∀ w : ℂ, A ≤ ‖w‖ → q (w,t) = 0) :
    ∃ C : ℝ, ∀ w : ℂ, ‖q (w,t)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) A).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ A
  · exact (hC w (by simpa only [Metric.mem_closedBall, dist_zero_right] using hw)).trans
      (le_max_left C 0)
  · rw [hs w (le_of_lt (lt_of_not_ge hw)), norm_zero]
    exact le_max_right C 0

/-- The margin of one places the whole support strictly inside the open disk. -/
theorem shifted_zero_outside (q : ℂ × ℝ → ℂ) (A t : ℝ) (a v : ℂ)
    (hs : ∀ w : ℂ, A ≤ ‖w‖ → q (w,t) = 0)
    (hv : ‖a‖ + A + 1 ≤ ‖v‖) : q (a-v,t) = 0 := by
  apply hs
  have htriangle : ‖v‖ ≤ ‖a‖ + ‖a-v‖ := by
    calc
      ‖v‖ = ‖a - (a-v)‖ := by congr 1; ring
      _ ≤ ‖a‖ + ‖a-v‖ := norm_sub_le _ _
  linarith

/-- Restriction and bounded multiplication at the same planar measure. -/
theorem product_integrableOn_disk (q : ℂ × ℝ → ℂ) (t : ℝ) (a : ℂ) (B : ℝ)
    (hB : 0 < B) (hc : Continuous (fun w : ℂ => q (w,t)))
    (hb : ∃ C : ℝ, ∀ w : ℂ, ‖q (w,t)‖ ≤ C) :
    IntegrableOn (fun v : ℂ => (Real.pi : ℂ)⁻¹ * v⁻¹ * q (a-v,t))
      (Metric.ball 0 B) volume := by
  have hk : IntegrableOn (fun v : ℂ => v⁻¹) (Metric.ball 0 B) volume := by
    simpa only [sub_zero] using
      KerRealLocal820KernelIntegral835.inverse_integrableOn_ball 0 B hB
  have hm : AEStronglyMeasurable (fun v : ℂ => q (a-v,t))
      (volume.restrict (Metric.ball 0 B)) :=
    (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hp := hk.bdd_mul hm (by
    obtain ⟨C, hC⟩ := hb
    exact ⟨C, fun v => hC (a-v)⟩)
  have hp' := hp.const_mul ((Real.pi : ℂ)⁻¹)
  exact hp'.congr (Filter.Eventually.of_forall fun v => by
    dsimp only
    ring)

/-- Extension by zero uses actual pointwise support, including the disk boundary. -/
theorem product_integrable_of_disk (q : ℂ × ℝ → ℂ) (A t : ℝ) (a : ℂ)
    (hs : ∀ w : ℂ, A ≤ ‖w‖ → q (w,t) = 0)
    (hi : IntegrableOn (fun v : ℂ => (Real.pi : ℂ)⁻¹ * v⁻¹ * q (a-v,t))
      (Metric.ball 0 (‖a‖ + A + 1)) volume) :
    Integrable (fun v : ℂ => (Real.pi : ℂ)⁻¹ * v⁻¹ * q (a-v,t)) volume := by
  apply (integrableOn_iff_integrable_of_support_subset (s := Metric.ball 0 (‖a‖ + A + 1))
    (fun v hv => ?_)).mp hi
  by_contra hn
  have hn' : ‖a‖ + A + 1 ≤ ‖v‖ := by
    simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hn
  exact hv (by simpa only [shifted_zero_outside q A t a v hs hn', mul_zero])

theorem cauchy_transform_integrable
    (J : Set ℝ) (hJ : IsOpen J) (q : ℂ × ℝ → ℂ)
    (A : ℝ) (hA : 0 < A)
    (hq : ContDiffOn ℝ (∞ : WithTop ℕ∞) q {u : ℂ × ℝ | u.2 ∈ J})
    (hsupp : ∀ w : ℂ, ∀ t : ℝ, t ∈ J → A ≤ ‖w‖ → q (w,t) = 0)
    (a : ℂ) (t : ℝ) (ht : t ∈ J) :
    Integrable (fun v : ℂ => (Real.pi : ℂ)⁻¹ * v⁻¹ * q (a-v,t)) volume := by
  have hc := continuous_slice J q hq.continuousOn t ht
  have hs := fun w => hsupp w t ht
  have hb := bounded_slice q A t hc hs
  have hB : 0 < ‖a‖ + A + 1 := by have := norm_nonneg a; linarith
  exact product_integrable_of_disk q A t a hs
    (product_integrableOn_disk q t a (‖a‖ + A + 1) hB hc hb)
end KerRealCauchyTransformIntegrable837
