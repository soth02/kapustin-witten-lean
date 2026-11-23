import Preparation338
import ScalarIBP336

set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate
namespace KWComplexIBP341
open MeasureTheory KWSeamm280 KWA3StaticSlices KWPairIBP336 KWCoordinates338

/-- First discriminator: a literal beta-reduced real projection equality. -/
theorem real_projection_ibp (f g : X3 → ℂ) (j : Fin 3)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hcf : HasCompactSupport f) (hcg : HasCompactSupport g) :
    (∫ x, spatialCoordDeriv (fun q => (f q).re) x j * (g x).re) =
      -(∫ x, (f x).re * spatialCoordDeriv (fun q => (g q).re) x j) := by
  exact scalar_spatial_ibp (fun q => (f q).re) (fun q => (g q).re) j
    (Complex.reCLM.contDiff.comp hf) (Complex.reCLM.contDiff.comp hg)
    (hcf.comp_left (g := Complex.re) (by simp))
    (hcg.comp_left (g := Complex.re) (by simp))

end KWComplexIBP341
