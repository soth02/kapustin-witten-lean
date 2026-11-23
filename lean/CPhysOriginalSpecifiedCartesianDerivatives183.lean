import CPhysOriginalRadialDerivativeDomain167
import CPhysOriginalRadialCartesianWitness167
import CPhysFourierAllAngleReconstruction069
import CPhysDomainPoleJet122
import CPhysDomainAngularCartesian123
set_option autoImplicit false
open scoped BigOperators ContDiff
open KWCPhys363
namespace CPhysOriginalSpecifiedCartesianDerivatives183

/-- The zero extension commutes with the original time derivative globally,
including both faces; no smoothness premise is needed for this equality. -/
theorem extend_original_radialDeriv
    (v : KWA3StaticSlices.SliceCorrection) (n : ℤ) (t x : ℝ) :
    extend (fun H : Height => radialDeriv v n t (H : ℝ)) x =
      radialDeriv v n t x := by
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
  · simp only [extend, dif_pos hx]
  · rw [extend, dif_neg hx]
    funext k
    change (0 : ℂ) = deriv (fun u : ℝ => extend (prof v n u) x k) t
    have hz : (fun u : ℝ => extend (prof v n u) x k) =
        (fun _ : ℝ => (0 : ℂ)) := by
      funext u
      simp only [extend, dif_neg hx, Pi.zero_apply]
    rw [hz, deriv_const]

theorem reconstruction_zero (n : ℤ) (g : P) (h : Height) :
    reconstruction n g h 0 = g h := by
  funext i
  simp [reconstruction, mv, U, phase, Matrix.one_apply, apply_ite]

/-- Value identification for a specified witness, not an existentially selected one. -/
theorem specified_value (n : ℤ) (g : P) (F : Cartesian → C24)
    (hrec : ∀ H : Height, ∀ phi : ℝ,
      F (spherePoint H phi) = reconstruction n g H phi)
    (h : ℝ) (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    extend g h = F ![s h, 0, h] := by
  have hh' : h ∈ Set.Ioc (0 : ℝ) 1 := ⟨hh.1, le_of_lt hh.2⟩
  have heq := hrec ⟨h, hh'⟩ 0
  rw [reconstruction_zero] at heq
  simpa [extend, hh', spherePoint, s, p] using heq.symm

/-- Chain rule along the meridian of the very same specified witness. -/
theorem specified_height (n : ℤ) (g : P) (F : Cartesian → C24)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F positiveHeight)
    (hrec : ∀ H : Height, ∀ phi : ℝ,
      F (spherePoint H phi) = reconstruction n g H phi)
    (h : ℝ) (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    heightDeriv g h = fderiv ℝ F ![s h, 0, h] ![-h / s h, 0, 1] := by
  have hmem : (![s h, 0, h] : Cartesian) ∈ positiveHeight := by
    simpa [positiveHeight] using hh.1
  have hd : DifferentiableAt ℝ F ![s h, 0, h] :=
    (hF.differentiableOn (by simp)).differentiableAt
      (CPhysDomainAngularCartesian123.positiveHeight_isOpen.mem_nhds hmem)
  have hcurve : HasDerivAt (fun x : ℝ => (![s x, 0, x] : Cartesian))
      ![-h / s h, 0, 1] h := by
    simpa only [s, p, neg_div] using CPhysDomainPoleJet122.meridian_hasDerivAt h hh
  have hc := hd.hasFDerivAt.comp_hasDerivAt h hcurve
  have he : extend g =ᶠ[nhds h] (fun x : ℝ => F ![s x, 0, x]) := by
    filter_upwards [isOpen_Ioo.mem_nhds hh] with x hx
    exact specified_value n g F hrec x hx
  have hgder := hc.congr_of_eventuallyEq he
  funext k
  exact (hasDerivAt_pi.mp hgder k).deriv

/-- Azimuthal differentiation of the same reconstruction. This helper is valid
at the legal pole too; the frozen consumer asks only for strict heights. -/
theorem specified_angular (n : ℤ) (g : P) (F : Cartesian → C24)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F positiveHeight)
    (hrec : ∀ H : Height, ∀ phi : ℝ,
      F (spherePoint H phi) = reconstruction n g H phi)
    (h : Height) :
    angular n g (h : ℝ) =
      fderiv ℝ F (spherePoint h 0) ![0, s (h : ℝ), 0] := by
  have hd : HasFDerivAt F (fderiv ℝ F (spherePoint h 0)) (spherePoint h 0) :=
    ((hF.differentiableOn (by simp)).differentiableAt
      (CPhysDomainAngularCartesian123.positiveHeight_isOpen.mem_nhds
        (CPhysDomainAngularCartesian123.spherePoint_mem_positiveHeight h 0))).hasFDerivAt
  have hc : HasDerivAt (fun phi => F (spherePoint h phi))
      (fderiv ℝ F (spherePoint h 0) ![0, s (h : ℝ), 0]) 0 :=
    hd.comp_hasDerivAt (0 : ℝ)
      (CPhysDomainAngularCartesian123.spherePoint_hasDerivAt_zero h)
  have heq : (fun phi => F (spherePoint h phi)) = reconstruction n g h := by
    funext phi
    exact hrec h phi
  rw [heq] at hc
  exact (CPhysReconstructionAzimuthDerivative098.reconstruction_hasDerivAt_zero n g h).unique hc

theorem original_specified_cartesian_derivative_dictionary
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t : ℝ) :
    let d : P := fun H : Height => radialDeriv v n t (H : ℝ);
    (∀ x : ℝ, extend d x = radialDeriv v n t x) ∧
      (∀ h ∈ Set.Ioo (0 : ℝ) 1,
        let x : Cartesian := ![s h, 0, h];
        let F : Cartesian → C24 := CPhysOriginalFourierDomain069.average v n t;
        let E : Cartesian → C24 := CPhysOriginalRadialDerivativeDomain167.radialWitness v n t;
        extend (prof v n t) h = F x ∧
        radialDeriv v n t h = E x ∧
        heightDeriv (prof v n t) h = fderiv ℝ F x ![-h / s h, 0, 1] ∧
        heightDeriv d h = fderiv ℝ E x ![-h / s h, 0, 1] ∧
        angular n (prof v n t) h = fderiv ℝ F x ![0, s h, 0] ∧
        angular n d h = fderiv ℝ E x ![0, s h, 0]) := by
  intro d
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (CPhysOriginalFourierDomain069.average v n t) positiveHeight :=
    (CPhysCartesianFourierAverage066.fourier_average_contDiff v hv n t).contDiffOn
  have hE : ContDiffOn ℝ (⊤ : ℕ∞)
      (CPhysOriginalRadialDerivativeDomain167.radialWitness v n t) positiveHeight :=
    (CPhysOriginalRadialCartesianWitness167.cartesian_radial_witness_smooth v hv n t).contDiffOn
  have hFR (H : Height) (phi : ℝ) :
      CPhysOriginalFourierDomain069.average v n t (spherePoint H phi) =
        reconstruction n (prof v n t) H phi :=
    CPhysFourierAllAngleReconstruction069.fourier_average_reconstruction v hv n t H phi
  have hER (H : Height) (phi : ℝ) :
      CPhysOriginalRadialDerivativeDomain167.radialWitness v n t (spherePoint H phi) =
        reconstruction n d H phi :=
    CPhysOriginalRadialDerivativeDomain167.radialWitness_reconstruction v hv n t H phi
  refine ⟨extend_original_radialDeriv v n t, ?_⟩
  intro h hh x F E
  have hvalueF := specified_value n (prof v n t) F hFR h hh
  have hvalueE := specified_value n d E hER h hh
  have hheightF := specified_height n (prof v n t) F hF hFR h hh
  have hheightE := specified_height n d E hE hER h hh
  have hh' : h ∈ Set.Ioc (0 : ℝ) 1 := ⟨hh.1, le_of_lt hh.2⟩
  have hangF := specified_angular n (prof v n t) F hF hFR ⟨h, hh'⟩
  have hangE := specified_angular n d E hE hER ⟨h, hh'⟩
  refine ⟨hvalueF, ?_, hheightF, hheightE, ?_, ?_⟩
  · rw [← extend_original_radialDeriv v n t h]
    exact hvalueE
  · simpa only [spherePoint, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, s, p] using hangF
  · simpa only [spherePoint, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, s, p] using hangE

end CPhysOriginalSpecifiedCartesianDerivatives183
