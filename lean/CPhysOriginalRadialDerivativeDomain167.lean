import CPhysOriginalRadialCartesianWitness167
import CPhysFourierAllAngleReconstruction069
import RDEApplication093
import CPhysOriginalFourierSupport079

set_option autoImplicit false
open scoped ContDiff

namespace CPhysOriginalRadialDerivativeDomain167
open KWCPhys363

/-- The explicit RDS Euler witness, with real scalar actions. -/
noncomputable def radialWitness
    (v : KWA3StaticSlices.SliceCorrection) (n : ℤ) (t : ℝ) : Cartesian → C24 :=
  let F0 := CPhysOriginalFourierDomain069.average v n 0
  fun z => Real.exp (t / 2) •
    ((1 / 2 : ℝ) • F0 (Real.exp t • z) +
      fderiv ℝ F0 (Real.exp t • z) (Real.exp t • z))

/-- Differentiate the literal all-angle reconstruction only in log-radius. -/
theorem radialWitness_reconstruction
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ)
    (h : Height) (phi : ℝ) :
    radialWitness v n t (spherePoint h phi) =
      reconstruction n (fun h : Height => radialDeriv v n t (h : ℝ)) h phi := by
  let L : C24 →L[ℝ] C24 := ContinuousLinearMap.pi
    (fun i => ∑ k : Fin 24, ((U phi i k : ℂ) * phase n phi) •
      (ContinuousLinearMap.proj k : C24 →L[ℝ] ℂ))
  have hL (q : C24) : L q = mv (U phi) (fun k => phase n phi * q k) := by
    funext i
    simp [L, mv, mul_assoc]
  have hfun : (fun u : ℝ => CPhysOriginalFourierDomain069.average v n u
      (spherePoint h phi)) = (fun u : ℝ => L (prof v n u h)) := by
    funext u
    rw [hL]
    exact CPhysFourierAllAngleReconstruction069.fourier_average_reconstruction
      v hv n u h phi
  have hleft : HasDerivAt
      (fun u : ℝ => CPhysOriginalFourierDomain069.average v n u (spherePoint h phi))
      (radialWitness v n t (spherePoint h phi)) t :=
    CPhysOriginalRadialCartesianWitness167.original_average_hasDerivAt_radial_witness
      v hv n t (spherePoint h phi)
  have hright : HasDerivAt (fun u : ℝ => L (prof v n u h))
      (L (radialDeriv v n t (h : ℝ))) t :=
    L.hasFDerivAt.comp_hasDerivAt t (RDEApplication093.radialDeriv_dictionary v hv n t h)
  rw [hfun] at hleft
  simpa only [hL, reconstruction] using hleft.unique hright

/-- The support supplier chooses eps before every mode and every log-radius. -/
theorem original_radialDeriv_equatorial_collar
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ (n : ℤ) (t : ℝ) (h : Height),
      (h : ℝ) < eps → radialDeriv v n t (h : ℝ) = 0 := by
  obtain ⟨lo, hi, eps, _, heps, hsupport⟩ :=
    CPhysOriginalFourierSupport079.original_profile_common_support v hv
  refine ⟨eps, heps, ?_⟩
  intro n t h hh
  have hz (u : ℝ) : prof v n u h = 0 :=
    hsupport n u h (Or.inr (Or.inr hh))
  have hext (u : ℝ) : extend (prof v n u) (h : ℝ) = 0 := by
    simpa only [extend, dif_pos h.property] using hz u
  funext k
  change deriv (fun u : ℝ => extend (prof v n u) (h : ℝ) k) t = 0
  have hconst : (fun u : ℝ => extend (prof v n u) (h : ℝ) k) =
      (fun _ : ℝ => (0 : ℂ)) := by
    funext u
    exact congrFun (hext u) k
  rw [hconst]
  exact deriv_const t 0

/-- The frozen RDM telescope: original signed Cartesian domain, pole included. -/
theorem original_radialDeriv_mem_Dn
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ) :
    KWCPhys363.Dn n
      (fun h : KWCPhys363.Height =>
        KWCPhys363.radialDeriv v n t (h : ℝ)) := by
  change (∃ F : Cartesian → C24,
    ContDiffOn ℝ (⊤ : ℕ∞) F positiveHeight ∧
      ∀ h : Height, ∀ phi : ℝ,
        F (spherePoint h phi) =
          reconstruction n (fun h : Height => radialDeriv v n t (h : ℝ)) h phi) ∧ _
  refine ⟨⟨radialWitness v n t, ?_, radialWitness_reconstruction v hv n t⟩, ?_⟩
  · exact (CPhysOriginalRadialCartesianWitness167.cartesian_radial_witness_smooth
      v hv n t).contDiffOn
  · obtain ⟨eps, heps, hcollar⟩ := original_radialDeriv_equatorial_collar v hv
    exact ⟨eps, heps, hcollar n t⟩

end CPhysOriginalRadialDerivativeDomain167
