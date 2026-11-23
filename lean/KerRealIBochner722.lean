import BochnerPairings722

set_option autoImplicit false
noncomputable section
namespace KWKerRealIBochner722
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWKerRealDomain722
open KWBochnerPairings722 KWModelFieldDeriv722 MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

/-- The actual four integrands are integrable; this does not assert IBochner722. -/
theorem four_pairings_integrable (f g : BochnerTest) :
    Integrable (fun q => ⟪D2 f q, D2 g q⟫_ℝ) spatialModelMeasure ∧
    Integrable (fun q => ∑ i : Fin 3,
      ⟪nablaCartesian f.val q i, nablaCartesian g.val q i⟫_ℝ) spatialModelMeasure ∧
    Integrable (fun q => ∑ i : Fin 3,
      ⟪diagonalAd (modelHiggs q i) (f.val q),
        diagonalAd (modelHiggs q i) (g.val q)⟫_ℝ) spatialModelMeasure ∧
    Integrable (fun q => ⟪f.val q, KWBochnerModel721.Xop q (g.val q)⟫_ℝ)
      spatialModelMeasure :=
  ⟨qD_integrable f g, qGrad_integrable f g, qAd_integrable f g, qX_integrable f g⟩

end KWKerRealIBochner722
