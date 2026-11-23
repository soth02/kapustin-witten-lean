import KerRealA1SmoothPotential846

set_option autoImplicit false
noncomputable section
open scoped ContDiff ENNReal
namespace Consumer846
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets
open KWSequential713 KWE3JetCarrier121 KWA3OutputL2
open KerRealStep5RowA1SmoothRepRegularize789

theorem exact_frozen_target (d : KWTargetApproximation.Data)
    (hd : KWTargetApproximation.ValidData d) (hs : KWMinimumTarget.ScalarData d) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (KerRealStep5RowA1LiteralSystemSmoothValue792.V d) KWA3SliceCore.spatialH :=
  KerRealA1SmoothPotential846.potential_contDiffOn d hd hs

/-- The new theorem fills exactly hV; hReg, hA and hsys remain explicit. -/
theorem smooth_value_with_literal_potential (d : KWTargetApproximation.Data)
    (hd : KWTargetApproximation.ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity) (X : E3)
    (hA : ∀ ξ : SpatialPoint, ξ ≠ 0 → Function.Bijective
      (fun u : FieldValue => ∑ j : Fin 3, ξ j •
        KerRealStep5RowA1LiteralSystemSmoothValue792.A j u))
    (hsys : ∀ᵐ z ∂spatialMeasure,
      ∑ j : Fin 3, KerRealStep5RowA1LiteralSystemSmoothValue792.A j
          (derivProj j ((X : SliceJetL2) z)) +
        KerRealStep5RowA1LiteralSystemSmoothValue792.V d z (realize X z) = 0) :
    ∃ g : SpatialPoint → FieldValue,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH ∧ g =ᵐ[spatialMeasure] realize X := by
  exact smooth_value_of_system hReg X KerRealStep5RowA1LiteralSystemSmoothValue792.A hA
    (KerRealStep5RowA1LiteralSystemSmoothValue792.V d)
    (KerRealA1SmoothPotential846.potential_contDiffOn d hd hs) hsys

end Consumer846
