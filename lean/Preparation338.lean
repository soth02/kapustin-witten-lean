import ScalarIBP336
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace ComplexConjugate
namespace KWCoordinates338
open MeasureTheory KWSzaHtail258 KWSeamm280 KWHx608 KWHx612 KWA3StaticSlices
open KWPairPrincipal314 KWPairIBP336

theorem spatial_continuous (f : X3 → ℝ) (j : Fin 3) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun x => spatialCoordDeriv f x j) := by
  have he : (fun x => spatialCoordDeriv f x j) =
      (fun x => fderiv ℝ f x (Pi.single j 1)) :=
    funext fun x => spatial_eq_fderiv f x j (hf.differentiable (by simp) x)
  rw [he]
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem spatial_compact (f : X3 → ℝ) (j : Fin 3)
    (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) :
    HasCompactSupport (fun x => spatialCoordDeriv f x j) := by
  have he : (fun x => spatialCoordDeriv f x j) =
      (fun x => fderiv ℝ f x (Pi.single j 1)) :=
    funext fun x => spatial_eq_fderiv f x j (hf.differentiable (by simp) x)
  rw [he]
  exact hcf.fderiv_apply (𝕜 := ℝ) (Pi.single j 1)

theorem scalar_products_integrable (f g : X3 → ℝ) (j : Fin 3)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hcf : HasCompactSupport f) :
    Integrable (fun x => spatialCoordDeriv f x j * g x) ∧
    Integrable (fun x => f x * spatialCoordDeriv g x j) ∧
    Integrable (fun x => f x * g x) := by
  exact ⟨((spatial_continuous f j hf).mul hg.continuous).integrable_of_hasCompactSupport
      (spatial_compact f j hf hcf).mul_right,
    (hf.continuous.mul (spatial_continuous g j hg)).integrable_of_hasCompactSupport
      hcf.mul_right,
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hcf.mul_right⟩

noncomputable def cderiv (j : Fin 3) (f : X3 → ℂ) (x : X3) : ℂ :=
  (spatialCoordDeriv (fun q => (f q).re) x j : ℂ) +
    Complex.I * (spatialCoordDeriv (fun q => (f q).im) x j : ℂ)

@[simp] theorem cderiv_re (j : Fin 3) (f : X3 → ℂ) (x : X3) :
    (cderiv j f x).re = spatialCoordDeriv (fun q => (f q).re) x j := by
  simp [cderiv]

@[simp] theorem cderiv_im (j : Fin 3) (f : X3 → ℂ) (x : X3) :
    (cderiv j f x).im = spatialCoordDeriv (fun q => (f q).im) x j := by
  simp [cderiv]

theorem cderiv_continuous (j : Fin 3) (f : X3 → ℂ) (hf : ContDiff ℝ ∞ f) :
    Continuous (cderiv j f) := by
  exact (Complex.continuous_ofReal.comp
    (spatial_continuous _ j (Complex.reCLM.contDiff.comp hf))).add
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (spatial_continuous _ j (Complex.imCLM.contDiff.comp hf))))

theorem cderiv_compact (j : Fin 3) (f : X3 → ℂ)
    (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) :
    HasCompactSupport (cderiv j f) := by
  exact ((spatial_compact _ j (Complex.reCLM.contDiff.comp hf)
      (hcf.comp_left (g := Complex.re) (by simp))).comp_left
        (g := fun r : ℝ => (r : ℂ)) (by simp)).add
    (((spatial_compact _ j (Complex.imCLM.contDiff.comp hf)
      (hcf.comp_left (g := Complex.im) (by simp))).comp_left
        (g := fun r : ℝ => (r : ℂ)) (by simp)).mul_left)

theorem complex_scalar_integrable (f g : X3 → ℂ) (j : Fin 3)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hcf : HasCompactSupport f) :
    Integrable (fun x => conj (cderiv j f x) * g x) ∧
    Integrable (fun x => conj (f x) * cderiv j g x) ∧
    Integrable (fun x => conj (f x) * g x) := by
  exact ⟨((cderiv_continuous j f hf).star.mul hg.continuous).integrable_of_hasCompactSupport
      ((cderiv_compact j f hf hcf).comp_left (g := fun z : ℂ => conj z) (by simp)).mul_right,
    (hf.continuous.star.mul (cderiv_continuous j g hg)).integrable_of_hasCompactSupport
      (hcf.comp_left (g := fun z : ℂ => conj z) (by simp)).mul_right,
    (hf.continuous.star.mul hg.continuous).integrable_of_hasCompactSupport
      (hcf.comp_left (g := fun z : ℂ => conj z) (by simp)).mul_right⟩

end KWCoordinates338
