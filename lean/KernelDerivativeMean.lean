import KernelCompactLimit
import KernelDerivativeBounds

/-! Signed derivative means of the actual four-dimensional Dirac kernel.
The limiting contact term is retained as an annular integration-by-parts
integral; no value or cancellation of that term is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KWKernelDerivativeMean
open KWTargetPerturbation KWDiracKernel KWKernelCompactLimit KWA3CoreIBP
open KWStaticKWDerivatives (coordDeriv)
open MeasureTheory Set Filter
open scoped Topology ContDiff

def mean (epsilon : ℝ) (eta : Point → ℝ) (i : Fin 4) (r c : Fin 8) : ℝ :=
  ∫ z, eta z * coordDeriv (fun x => kernel epsilon x r c) z i

def contactMean (eta : Point → ℝ) (i : Fin 4) (r c : Fin 8) : ℝ :=
  -(∫ z, D eta i z * kernel 0 z r c)

theorem mean_integrable (epsilon : ℝ) (he : epsilon ≠ 0)
    (eta : Point → ℝ) (h : ContDiff ℝ ∞ eta) (hc : HasCompactSupport eta)
    (i : Fin 4) (r c : Fin 8) :
    Integrable (fun z => eta z * coordDeriv (fun x => kernel epsilon x r c) z i) := by
  exact (h.continuous.mul (D_smooth _ (kernel_smooth epsilon he r c) i).continuous).integrable_of_hasCompactSupport
      (hc.mono (by intro z hz hz0; exact hz (by simp [hz0])))

theorem cutoff_derivative_kernel_integrable (epsilon : ℝ)
    (eta : Point → ℝ) (h : ContDiff ℝ ∞ eta) (hc : HasCompactSupport eta)
    (i : Fin 4) (r c : Fin 8) :
    Integrable (fun z => D eta i z * kernel epsilon z r c) := by
  simpa only [mul_comm] using compact_kernel_integrable epsilon r c (D eta i)
    (D_smooth eta h i).continuous (D_compact eta h hc i)

theorem mean_eq_negative_kernel_cutoff_derivative (epsilon : ℝ) (he : epsilon ≠ 0)
    (eta : Point → ℝ) (h : ContDiff ℝ ∞ eta) (hc : HasCompactSupport eta)
    (i : Fin 4) (r c : Fin 8) :
    mean epsilon eta i r c = -(∫ z, D eta i z * kernel epsilon z r c) := by
  have hi := integral_mul_D_compact_right (fun z => kernel epsilon z r c) eta
    (kernel_smooth epsilon he r c) h hc i
  simpa only [mean, D, mul_comm, neg_neg] using (congrArg Neg.neg hi).symm

theorem negative_kernel_cutoff_derivative_tendsto
    (eta : Point → ℝ) (h : ContDiff ℝ ∞ eta) (hc : HasCompactSupport eta)
    (i : Fin 4) (r c : Fin 8) :
    Tendsto (fun epsilon : ℝ => -(∫ z, D eta i z * kernel epsilon z r c))
      (𝓝 0) (𝓝 (contactMean eta i r c)) := by
  simpa only [contactMean, mul_comm] using
    (compact_kernel_limit r c (D eta i) (D_smooth eta h i).continuous
      (D_compact eta h hc i)).neg

theorem mean_tendsto_contact
    (eta : Point → ℝ) (h : ContDiff ℝ ∞ eta) (hc : HasCompactSupport eta)
    (i : Fin 4) (r c : Fin 8) :
    Tendsto (fun epsilon : ℝ => mean epsilon eta i r c)
      (𝓝[≠] 0) (𝓝 (contactMean eta i r c)) := by
  have ht := (negative_kernel_cutoff_derivative_tendsto eta h hc i r c).mono_left
    (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from inf_le_left)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon he
  exact (mean_eq_negative_kernel_cutoff_derivative epsilon he eta h hc i r c).symm

end KWKernelDerivativeMean
