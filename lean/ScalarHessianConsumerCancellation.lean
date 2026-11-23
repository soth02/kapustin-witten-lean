import ScalarHessianConsumerAnnularIntegrals

/-! The centered forcing cancellation is an actual integral identity. The
source equation is needed only where the chosen cutoff can be nonzero. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarHessianConsumer
open KWA3ScalarRescaleDefs MeasureTheory Set
open KWNewtonKernel (newton regularizedMass)
open scoped ContDiff

theorem actual_cancellation_identity (epsilon : ℝ) (he : epsilon≠0)
    (chi f g : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hcc : HasCompactSupport chi)
    (hPDE : ∀z∈tsupport chi,laplacian f z=g z) (i j : Fin 3) :
    Integrable (fun z=>chi z*hessian (newton epsilon) z i j*(g z-g 0)) ∧
    -(∫z,regularizedMass epsilon z*hessian (fun w=>chi w*f w) z j i)=
      (∫z,chi z*hessian (newton epsilon) z i j*(g z-g 0))+
      g 0*(∫z,newton epsilon z*hessian chi z j i)-
      (∫z,f z*cutoffError chi (fun w=>hessian (newton epsilon) w i j) z) := by
  have hN := KWNewtonKernel.newton_smooth epsilon he
  have hH := derivative_smooth _ (derivative_smooth _ hN i) j
  have hA : Integrable (fun z=>chi z*hessian (newton epsilon) z i j*laplacian f z) := by
    have ht := compact_product_integrable _ chi
      (hH.continuous.mul (laplacian_smooth f hf).continuous) hc.continuous hcc
    convert ht using 1
    funext z
    unfold hessian
    ring
  have hB : Integrable (fun z=>chi z*hessian (newton epsilon) z i j) := by
    have ht := compact_product_integrable _ chi hH.continuous hc.continuous hcc
    convert ht using 1
    funext z
    unfold hessian
    ring
  have heq : (fun z=>chi z*hessian (newton epsilon) z i j*(g z-g 0))=
      fun z=>chi z*hessian (newton epsilon) z i j*laplacian f z-
        g 0*(chi z*hessian (newton epsilon) z i j) := by
    funext z
    by_cases hz : z∈tsupport chi
    · rw [hPDE z hz]
      ring
    · have hz0 : chi z=0 := by
        by_contra hn
        exact hz (subset_tsupport chi hn)
      simp [hz0]
  have hInt : Integrable (fun z=>chi z*hessian (newton epsilon) z i j*(g z-g 0)) := by
    rw [heq]
    exact hA.sub (hB.const_mul (g 0))
  refine ⟨hInt,?_⟩
  have hs : (∫z,chi z*hessian (newton epsilon) z i j*(g z-g 0))=
      (∫z,chi z*hessian (newton epsilon) z i j*laplacian f z)-
        g 0*(∫z,newton epsilon z*hessian chi z j i) := by
    rw [heq,integral_sub hA (hB.const_mul (g 0)),integral_const_mul,
      mean_hessian_identity chi hc hcc epsilon he i j]
  have hg := actual_newton_identity epsilon he chi f hc hf hcc i j
  linarith only [hs,hg]

end KWScalarHessianConsumer
