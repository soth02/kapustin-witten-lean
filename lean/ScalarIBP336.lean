import Principal328
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ContDiff.WithLp

set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace KWPairIBP336
open MeasureTheory KWSzaHtail258 KWSeamm280 KWHx608 KWHx612 KWA3StaticSlices

theorem spatial_eq_fderiv (f : X3 → ℝ) (x : X3) (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) :
    spatialCoordDeriv f x j = fderiv ℝ f x (Pi.single j 1) := by
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq (x j)
    (hasDerivAt_update x j (x j)) (by simp)
  simpa only [Function.update_eq_self, spatialCoordDeriv] using h.deriv

theorem scalar_ibp (f g : X3 → ℝ) (j : Fin 3)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hcf : HasCompactSupport f) (hcg : HasCompactSupport g) :
    (∫ x, fderiv ℝ f x (Pi.single j 1) * g x) =
      -(∫ x, f x * fderiv ℝ g x (Pi.single j 1)) := by
  have hdf : Continuous (fun x => fderiv ℝ f x (Pi.single j 1)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdg : Continuous (fun x => fderiv ℝ g x (Pi.single j 1)) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi₁ : Integrable (fun x => fderiv ℝ f x (Pi.single j 1) * g x) :=
    (hdf.mul hg.continuous).integrable_of_hasCompactSupport
      ((hcf.fderiv_apply (𝕜 := ℝ) (Pi.single j 1)).mul_right)
  have hi₂ : Integrable (fun x => f x * fderiv ℝ g x (Pi.single j 1)) :=
    (hf.continuous.mul hdg).integrable_of_hasCompactSupport hcf.mul_right
  have hi₃ : Integrable (fun x => f x * g x) :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hcf.mul_right
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    hi₁ hi₂ hi₃ (hf.differentiable (by simp)) (hg.differentiable (by simp))
  simpa using (congrArg Neg.neg h).symm

theorem scalar_spatial_ibp (f g : X3 → ℝ) (j : Fin 3)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hcf : HasCompactSupport f) (hcg : HasCompactSupport g) :
    (∫ x, spatialCoordDeriv f x j * g x) =
      -(∫ x, f x * spatialCoordDeriv g x j) := by
  simp_rw [spatial_eq_fderiv f _ j (hf.differentiable (by simp) _),
    spatial_eq_fderiv g _ j (hg.differentiable (by simp) _)]
  exact scalar_ibp f g j hf hg hcf hcg

theorem real_coord_smooth (v : testSpace) (rk : Fin 8 × Fin 3) :
    ContDiff ℝ ∞ (fun x => (v.val x rk).re) :=
  Complex.reCLM.contDiff.comp
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) rk).contDiff.comp v.property.1)

theorem imag_coord_smooth (v : testSpace) (rk : Fin 8 × Fin 3) :
    ContDiff ℝ ∞ (fun x => (v.val x rk).im) :=
  Complex.imCLM.contDiff.comp
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) rk).contDiff.comp v.property.1)

theorem real_coord_compact (v : testSpace) (rk : Fin 8 × Fin 3) :
    HasCompactSupport (fun x => (v.val x rk).re) :=
  v.property.2.1.comp_left (g := fun z : CValue => (z rk).re) (by simp)

theorem imag_coord_compact (v : testSpace) (rk : Fin 8 × Fin 3) :
    HasCompactSupport (fun x => (v.val x rk).im) :=
  v.property.2.1.comp_left (g := fun z : CValue => (z rk).im) (by simp)

theorem actual_real_coord_ibp (v w : testSpace) (j : Fin 3)
    (a b : Fin 8 × Fin 3) :
    (∫ x, spatialCoordDeriv (fun q => (v.val q a).re) x j * (w.val x b).re) =
      -(∫ x, (v.val x a).re * spatialCoordDeriv (fun q => (w.val q b).re) x j) :=
  scalar_spatial_ibp _ _ j (real_coord_smooth v a) (real_coord_smooth w b)
    (real_coord_compact v a) (real_coord_compact w b)

end KWPairIBP336
