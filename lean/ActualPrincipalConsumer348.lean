import ActualPrincipal348

set_option autoImplicit false
noncomputable section
namespace KWActualPrincipalConsumer348
open MeasureTheory

/-- Literal same-type export of the frozen residual; only the original SliceCore is assumed. -/
theorem actual_slice_principal_energy (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) :
    (∫ z, ‖KWA3OutputL2.pack (KWA3StaticTimeSplit.normalize
        (KWPrincipalSymbol.orderedRows 0 0 0 0 (KWA3StaticSlices.sliceJets v.1 z)
          (KWA3StaticSlices.sliceJets v.2 z)))‖ ^ 2 ∂KWA3SliceMeasure.spatialMeasure) =
      ∫ z, ∑ j : Fin 3, ∑ i : Fin 4, ∑ k : Fin 3,
        ((KWA3StaticSlices.spatialCoordDeriv (fun q => v.1 q i k) z j)^2 +
         (KWA3StaticSlices.spatialCoordDeriv (fun q => v.2 q i k) z j)^2)
        ∂KWA3SliceMeasure.spatialMeasure :=
  KWActualPrincipal348.actual_principal_energy v hv

end KWActualPrincipalConsumer348
