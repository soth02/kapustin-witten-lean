import ScalarHessianRepresentationLimits
import AnnularTranslationLimit
import AnnularTranslationMean

/-! The singular Newton representation follows by taking limits in the
actual regularized coordinate-derivative identity. The scalar PDE is used
only on the translated support of the cutoff. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarHessianRepresentation
open KWA3ScalarRescaleDefs KWScalarHessianConsumer
open KWNewtonKernel (newton newtonMass regularizedMass)
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

/-- Exact signed Hessian representation at any center x. The j,i order is
the genuine transpose supplied by double integration by parts. All three
right-hand terms are literal integrals of the actual singular Newton kernel. -/
theorem actual_singular_hessian_representation (chi f g : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi)
    (ho : ∀u∈ball (0:Spatial) (1/16),chi u=1)
    (R : ℝ) (hR : 0≤R) (hs : tsupport chi⊆ball (0:Spatial) R)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hg : Continuous g)
    (F : ℝ) (hF : 0≤F)
    (hH : ∀x y,|g x-g y|≤F*(dist x y)^(1/3:ℝ))
    (x : Spatial) (hPDE : ∀u∈tsupport chi,laplacian f (x+u)=g (x+u))
    (i j : Fin 3) :
    -(newtonMass*hessian f x j i)=
      (∫u,chi u*hessian (newton 0) u i j*(g (x+u)-g x))+
      g x*(∫u,newton 0 u*hessian chi u j i)-
      (∫u,f (x+u)*cutoffError chi (fun v=>hessian (newton 0) v i j) u) := by
  obtain ⟨D,hD,hDb⟩ := KWNewtonKernel.compact_test_bound chi hc.continuous hcc
  have hMass := (translated_cutoff_mass_tendsto chi f hc hcc ho hf x j i).neg
  have hT := (translated_increment_tendsto chi g hc.continuous R D F hR hD hF hs hDb
    hg hH x i j).2.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have hJ := (KWAnnularTranslation.actual_mean_integral_tendsto chi hc hcc ho j i).mono_left
    (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have hE := (KWAnnularTranslation.actual_error_integral_tendsto chi hc hcc ho
    (fun u=>f (x+u)) ((translated_scalar_smooth f hf x).continuous) i j).mono_left
    (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have hgx : Tendsto (fun _ : ℝ=>g x) (𝓝[>] 0) (𝓝 (g x)) := tendsto_const_nhds
  have hRight := (hT.add (hgx.mul hJ)).sub hE
  have hEq :
      (fun epsilon : ℝ=>
        (∫u,chi u*hessian (newton epsilon) u i j*(g (x+u)-g x))+
        g x*(∫u,newton epsilon u*hessian chi u j i)-
        (∫u,f (x+u)*cutoffError chi (fun v=>hessian (newton epsilon) v i j) u))
      =ᶠ[𝓝[>] 0]
      (fun epsilon : ℝ=>-(∫u,regularizedMass epsilon u*
        hessian (fun v=>chi v*f (x+v)) u j i)) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon he
    have hp : ∀u∈tsupport chi,laplacian (fun v=>f (x+v)) u=g (x+u) := by
      intro u hu
      rw [translated_scalar_laplacian f hf x u]
      exact hPDE u hu
    have h := (actual_cancellation_identity epsilon (ne_of_gt he) chi
      (fun u=>f (x+u)) (fun u=>g (x+u)) hc (translated_scalar_smooth f hf x) hcc hp i j).2
    simpa only [add_zero] using h.symm
  exact tendsto_nhds_unique hMass (hRight.congr' hEq)

end KWScalarHessianRepresentation
