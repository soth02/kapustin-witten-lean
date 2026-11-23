import ComplexScalar341

set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate
namespace KWComplexIBP341Consumer
open MeasureTheory KWSeamm280 KWCoordinates338 KWHx612

theorem scalar (f g : X3 → ℂ) (j : Fin 3)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hcf : HasCompactSupport f) (hcg : HasCompactSupport g) :
    (∫ x, conj (cderiv j f x) * g x) =
      -(∫ x, conj (f x) * cderiv j g x) :=
  KWComplexIBP341.complex_scalar_ibp f g j hf hg hcf hcg

theorem coordinates (v w : testSpace) (j : Fin 3) (a b : Fin 8 × Fin 3) :
    (∫ x, conj (cderiv j (fun q => v.val q a) x) * w.val x b) =
      -(∫ x, conj (v.val x a) * cderiv j (fun q => w.val q b) x) :=
  KWComplexIBP341.actual_complex_coord_ibp v w j a b

end KWComplexIBP341Consumer
