import KerRealOriginalStoredSystem869
import KerRealStep5RowA1SymbolBijective805
import Consumer846
set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace KerRealOriginalSmoothValue870
theorem smooth_value_of_original_null
    (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
    (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) (C : ℝ)
    (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C)
    (X : KWE3JetCarrier121.E3)
    (hnull : KWCoreLowerBoundTyped161.Hact d C hB X = 0) :
    ∃ g : KWA3StaticSlices.SpatialPoint → KWSequential713.FieldValue,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) g KWA3SliceCore.spatialH ∧
      g =ᵐ[KWA3SliceMeasure.spatialMeasure] KWE3JetCarrier121.realize X := by
  have hsys := KerRealOriginalStoredSystem869.stored_system_of_Hact_zero
    d hd hs C hB X hnull
  exact Consumer846.smooth_value_with_literal_potential d hd hs hReg X
    KerRealStep5RowA1SymbolBijective805.literal_symbol_bijective hsys
end KerRealOriginalSmoothValue870
