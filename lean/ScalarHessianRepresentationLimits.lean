import ScalarHessianTransportGeometry
import NewtonCancellationCutoff
import ScalarHessianConsumerCancellation

/-! Actual regularized mass and centered source pairings at an arbitrary
scalar point. The derivatives are the original coordinate derivatives. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarHessianRepresentation
open KWA3ScalarRescaleDefs KWScalarHessianConsumer KWScalarAffineJets
open KWNewtonKernel (newton newtonMass regularizedMass)
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

theorem translated_scalar_smooth (f : Spatial→ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (x : Spatial) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun u=>f (x+u)) :=
  hf.comp (contDiff_const.add contDiff_id)

theorem translated_scalar_hessian (f : Spatial→ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (x u : Spatial) (i j : Fin 3) :
    hessian (fun v=>f (x+v)) u i j=hessian f (x+u) i j := by
  simpa using affine_hessian univ isOpen_univ f hf.contDiffOn x 1 u (mem_univ _) i j

theorem translated_scalar_laplacian (f : Spatial→ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (x u : Spatial) :
    laplacian (fun v=>f (x+v)) u=laplacian f (x+u) := by
  simpa using affine_laplacian univ isOpen_univ f hf.contDiffOn x 1 u (mem_univ _)

theorem translated_cutoff_mass_tendsto (chi f : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi)
    (ho : ∀u∈ball (0:Spatial) (1/16),chi u=1)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (x : Spatial) (i j : Fin 3) :
    Tendsto (fun epsilon : ℝ=>∫u,regularizedMass epsilon u*
      hessian (fun v=>chi v*f (x+v)) u i j)
      (𝓝[>] 0) (𝓝 (newtonMass*hessian f x i j)) := by
  have hfx := translated_scalar_smooth f hf x
  have hsm := hc.mul hfx
  have hcp := scalar_localized_compact chi (fun u=>f (x+u)) hcc
  have hh := derivative_smooth _ (derivative_smooth _ hsm i) j
  have hhc := derivative_compact _ (derivative_smooth _ hsm i)
    (derivative_compact _ hsm hcp i) j
  have h := KWNewtonKernel.regularized_center_identity
    (fun u=>hessian (fun v=>chi v*f (x+v)) u i j) hh.continuous hhc
  simpa only [localized_hessian_recovery chi (fun u=>f (x+u)) ho i j,
    translated_scalar_hessian f hf x 0 i j,add_zero] using h

theorem translated_increment_tendsto (chi g : Spatial→ℝ)
    (hc : Continuous chi) (R D F : ℝ) (hR : 0≤R) (hD : 0≤D) (hF : 0≤F)
    (hs : tsupport chi⊆ball (0:Spatial) R) (hb : ∀u,|chi u|≤D)
    (hg : Continuous g)
    (hH : ∀x y,|g x-g y|≤F*(dist x y)^(1/3:ℝ)) (x : Spatial) (i j : Fin 3) :
    (∀epsilon : ℝ,Integrable (fun u=>chi u*hessian (newton epsilon) u i j*(g (x+u)-g x))) ∧
    Tendsto (fun epsilon : ℝ=>∫u,chi u*hessian (newton epsilon) u i j*(g (x+u)-g x))
      (𝓝 0) (𝓝 (∫u,chi u*hessian (newton 0) u i j*(g (x+u)-g x))) := by
  have hgh : ∀u∈KWNewtonCancellation.scalarBox R,
      |g (x+u)-g (x+0)|≤F*‖u‖^(1/3:ℝ) := by
    intro u _hu
    have hd : dist (x+u) x=‖u‖ := by simp [dist_eq_norm]
    simpa only [add_zero,hd] using hH (x+u) x
  have h := KWNewtonCancellation.cutoff_hessian_increment R D F hR hD hF chi
    (fun u=>g (x+u)) hc.aestronglyMeasurable hs (fun u _=>hb u)
    ((hg.comp (continuous_const.add continuous_id)).aestronglyMeasurable.restrict)
    hgh i j
  have he (epsilon : ℝ) :
      (fun u=>hessian (newton epsilon) u i j*chi u*(g (x+u)-g (x+0)))=
      (fun u=>chi u*hessian (newton epsilon) u i j*(g (x+u)-g x)) := by
    funext u
    simp only [add_zero]
    ring
  simp_rw [he] at h
  exact ⟨fun epsilon=>(h.1 epsilon).1,h.2⟩

end KWScalarHessianRepresentation
