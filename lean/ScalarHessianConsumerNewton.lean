import ScalarHessianConsumerIdentity
import NewtonKernelLaplacian
import NewtonMass

/-! Instantiation with the literal signed regularized Newtonian kernel. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarHessianConsumer
open KWA3ScalarRescaleDefs MeasureTheory
open KWNewtonKernel (newton regularizedMass)
open scoped ContDiff

theorem newton_laplacian_mass (epsilon : ℝ) (he : epsilon≠0) :
    laplacian (newton epsilon)=fun z=>-regularizedMass epsilon z := by
  funext z
  rw [KWNewtonKernel.regularized_laplacian epsilon he]
  unfold regularizedMass
  ring

theorem regularized_mass_smooth (epsilon : ℝ) (he : epsilon≠0) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (regularizedMass epsilon) := by
  have h := (laplacian_smooth (newton epsilon) (KWNewtonKernel.newton_smooth epsilon he)).neg
  have heq : (fun z=>-laplacian (newton epsilon) z)=regularizedMass epsilon := by
    funext z
    rw [newton_laplacian_mass epsilon he]
    simp
  rwa [heq] at h

theorem actual_newton_identity (epsilon : ℝ) (he : epsilon≠0)
    (chi f : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hcc : HasCompactSupport chi) (i j : Fin 3) :
    (∫z,chi z*hessian (newton epsilon) z i j*laplacian f z)=
      -(∫z,regularizedMass epsilon z*hessian (fun w=>chi w*f w) z j i)+
      ∫z,f z*cutoffError chi (fun w=>hessian (newton epsilon) w i j) z :=
  regularized_identity (newton epsilon) (regularizedMass epsilon) chi f
    (KWNewtonKernel.newton_smooth epsilon he) (regularized_mass_smooth epsilon he)
    hc hf hcc (newton_laplacian_mass epsilon he) i j

end KWScalarHessianConsumer
