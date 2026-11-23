import KernelDerivativeCenteredEnvelope
import HolderCenteredMajorantConsumer
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Uniform convergence of the actual centered derivative integral.
The scalar envelope is independent of the evaluation center. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace KWKernelDerivativeCentered
open KWTargetPerturbation KWDiracKernel KWHolderCenteredMajorant
open MeasureTheory Set Filter Metric Real
open scoped Topology

theorem centered_integral_parameter_bound (alpha R epsilon A M : ℝ) (ha : 0 < alpha)
    (ha1 : alpha < 1) (hR : 0 ≤ R) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (eta g : Point → ℝ) (he : Continuous eta) (hgc : Continuous g)
    (heta : ∀ z, |eta z| ≤ A) (hg : ∀ x y, |g x-g y| ≤ M*‖x-y‖^alpha)
    (hs : Function.support eta ⊆ ball (0:Point) R)
    (i : Fin 4) (r c : Fin 8) (x : Point) :
    |centeredIntegral epsilon i r c eta g x-centeredIntegral 0 i r c eta g x| ≤
      M * ∫ z, parameterEnvelope alpha epsilon eta i r c z := by
  have hi := (full_centered_integral alpha R epsilon A M ha ha1 hR hA hM
    i r c eta g he hgc heta hg hs x).1
  have h0 := (full_centered_integral alpha R 0 A M ha ha1 hR hA hM
    i r c eta g he hgc heta hg hs x).1
  have heps := envelope_integrable alpha R epsilon A ha ha1 hA eta he heta hs i r c
  unfold centeredIntegral
  rw [← integral_sub hi h0]
  calc
    _ ≤ ∫ z, ‖derivativeIntegrand epsilon i r c eta (centeredSource g x) z -
        derivativeIntegrand 0 i r c eta (centeredSource g x) z‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun z => derivativeIntegrand epsilon i r c eta (centeredSource g x) z -
          derivativeIntegrand 0 i r c eta (centeredSource g x) z)
    _ ≤ ∫ z, M*parameterEnvelope alpha epsilon eta i r c z := by
      have hdiff : Integrable (fun z => derivativeIntegrand epsilon i r c eta (centeredSource g x) z -
          derivativeIntegrand 0 i r c eta (centeredSource g x) z) := hi.sub h0
      apply integral_mono_ae hdiff.norm (heps.const_mul M)
      filter_upwards [] with z
      have heq : derivativeIntegrand epsilon i r c eta (centeredSource g x) z -
          derivativeIntegrand 0 i r c eta (centeredSource g x) z =
          eta z * (KWStaticKWDerivatives.coordDeriv (fun q => kernel epsilon q r c) z i -
            KWStaticKWDerivatives.coordDeriv (fun q => kernel 0 q r c) z i) * centeredSource g x z := by
        unfold derivativeIntegrand
        ring
      change ‖derivativeIntegrand epsilon i r c eta (centeredSource g x) z -
        derivativeIntegrand 0 i r c eta (centeredSource g x) z‖ ≤ _
      rw [heq, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      calc
        _ ≤ (|eta z| * |KWStaticKWDerivatives.coordDeriv (fun q => kernel epsilon q r c) z i -
            KWStaticKWDerivatives.coordDeriv (fun q => kernel 0 q r c) z i|) * (M*‖z‖^alpha) :=
          mul_le_mul_of_nonneg_left (centered_source_bound alpha M g hg x z) (by positivity)
        _ = _ := by unfold parameterEnvelope; ring
    _ = _ := integral_const_mul _ _

theorem centered_integral_tendstoUniformly (alpha R A M : ℝ) (ha : 0 < alpha)
    (ha1 : alpha < 1) (hR : 0 ≤ R) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (eta g : Point → ℝ) (he : Continuous eta) (hgc : Continuous g)
    (heta : ∀ z, |eta z| ≤ A) (hg : ∀ x y, |g x-g y| ≤ M*‖x-y‖^alpha)
    (hs : Function.support eta ⊆ ball (0:Point) R) (i : Fin 4) (r c : Fin 8) :
    TendstoUniformly (fun epsilon : ℝ => centeredIntegral epsilon i r c eta g)
      (centeredIntegral 0 i r c eta g) (𝓝 0) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro e he0
  have ht := (integral_envelope_tendsto_zero alpha R A ha ha1 hA eta he heta hs i r c).const_mul M
  simp only [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he0)] with epsilon heps
  intro x
  rw [dist_comm, Real.dist_eq]
  exact (centered_integral_parameter_bound alpha R epsilon A M ha ha1 hR hA hM
    eta g he hgc heta hg hs i r c x).trans_lt heps

end KWKernelDerivativeCentered
