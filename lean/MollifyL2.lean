import WeightedCS
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

set_option autoImplicit false
open MeasureTheory ContinuousLinearMap

namespace WZMollifyL2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The frozen INPUT2/004/L6 consumer, on the whole real line with Lebesgue measure.
No positivity, unit mass, smoothness or operator hypothesis is imposed on the kernel. -/
theorem mollify_sq_integrable {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκc : HasCompactSupport κ) {G : ℝ → E}
    (hGm : AEStronglyMeasurable G volume)
    (hG2 : Integrable (fun t => ‖G t‖ ^ 2)) :
    LocallyIntegrable G ∧
      Integrable (fun s : ℝ => ‖∫ t, κ (s - t) • G t‖ ^ 2) := by
  have hLp : MemLp G 2 volume := (memLp_two_iff_integrable_sq_norm hGm).2 hG2
  have hloc : LocallyIntegrable G := hLp.locallyIntegrable (by norm_num)
  refine ⟨hloc, ?_⟩
  have hnloc : LocallyIntegrable (fun t => ‖G t‖) :=
    hLp.norm.locallyIntegrable (by norm_num)
  have hkn : Integrable (fun t => ‖κ t‖) :=
    hκ.norm.integrable_of_hasCompactSupport hκc.norm
  have hA (s : ℝ) : Integrable (fun t => ‖κ (s - t)‖) := by
    have h := hκc.norm.convolutionExists_left (μ := volume) (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
      hκ.norm (locallyIntegrable_const (1 : ℝ)) s
    simpa only [lsmul_apply, smul_eq_mul, mul_one] using
      convolutionExistsAt_iff_integrable_swap.mp h
  have hB (s : ℝ) : Integrable (fun t => ‖κ (s - t)‖ * ‖G t‖) := by
    have h := hκc.norm.convolutionExists_left (μ := volume) (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
      hκ.norm hnloc s
    simpa only [lsmul_apply, smul_eq_mul] using
      convolutionExistsAt_iff_integrable_swap.mp h
  have hC (s : ℝ) : Integrable (fun t => ‖κ (s - t)‖ * ‖G t‖ ^ 2) := by
    have h := hκc.norm.convolutionExists_left (μ := volume) (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
      hκ.norm hG2.locallyIntegrable s
    simpa only [lsmul_apply, smul_eq_mul] using
      convolutionExistsAt_iff_integrable_swap.mp h
  have hbound (s : ℝ) : ‖∫ t, κ (s - t) • G t‖ ^ 2 ≤
      (∫ t, ‖κ t‖) * ∫ t, ‖κ (s - t)‖ * ‖G t‖ ^ 2 := by
    have hcs := weighted_cauchy_schwarz (fun t => norm_nonneg (κ (s - t)))
      (hA s) (hB s) (hC s)
    rw [integral_sub_left_eq_self (fun t => ‖κ t‖) volume s] at hcs
    have hnorm := norm_integral_le_integral_norm (μ := volume) (fun t => κ (s - t) • G t)
    simp only [norm_smul] at hnorm
    have hbn : 0 ≤ ∫ t, ‖κ (s - t)‖ * ‖G t‖ :=
      integral_nonneg (fun t => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith [norm_nonneg (∫ t, κ (s - t) • G t)]
  have hdom : Integrable (fun s : ℝ =>
      (∫ t, ‖κ t‖) * ∫ t, ‖κ (s - t)‖ * ‖G t‖ ^ 2) := by
    have hconv := hkn.integrable_convolution
      (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hG2
    have heq : convolution (fun t => ‖κ t‖) (fun t => ‖G t‖ ^ 2)
        (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) volume =
        (fun s => ∫ t, ‖κ (s - t)‖ * ‖G t‖ ^ 2) := by
      funext s
      simp only [convolution_lsmul_swap, smul_eq_mul]
    rw [heq] at hconv
    exact hconv.const_mul _
  have hcontinuous : Continuous (fun s : ℝ => ∫ t, κ (s - t) • G t) := by
    have h := hκc.continuous_convolution_left
      (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) hκ hloc
    have heq : convolution κ G (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) volume =
        (fun s => ∫ t, κ (s - t) • G t) := by
      funext s
      exact convolution_lsmul_swap
    rwa [heq] at h
  apply hdom.mono' ((hcontinuous.norm.pow 2).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun s => by
    rw [Real.norm_of_nonneg (sq_nonneg (‖∫ t, κ (s - t) • G t‖))]
    exact hbound s)

end WZMollifyL2
