import KerRealSectorAssemblyStations174
import KerRealOriginalSector4Vanishing1644
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
namespace KerRealStationsWithoutOddSix1646
theorem kerreal_of_remaining_stations1646
    (hE6 : ∀ (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
      (hA : KWKerRealSourceBindCore717.IAngular)
      (hS : KerRealPositiveIntervalImports941.SourceISpecPositive941)
      (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
      (hs : KWMinimumTarget.ScalarData d) (C : ℝ)
      (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C) (X : KWE3JetCarrier121.E3),
      KWCoreLowerBoundTyped161.Hact d C hB X = 0 →
        KWJoinObjects796.proj (2 : Fin 5) (KWE3JetCarrier121.realize X)
          =ᵐ[KWA3SliceMeasure.spatialMeasure] 0)
    (hO4 : ∀ (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
      (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
      (hs : KWMinimumTarget.ScalarData d) (C : ℝ)
      (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C) (X : KWE3JetCarrier121.E3),
      KWCoreLowerBoundTyped161.Hact d C hB X = 0 →
        KWJoinObjects796.proj (3 : Fin 5) (KWE3JetCarrier121.realize X)
          =ᵐ[KWA3SliceMeasure.spatialMeasure] 0)
    :
    ∀ (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
      (hA : KWKerRealSourceBindCore717.IAngular)
      (hS : KerRealPositiveIntervalImports941.SourceISpecPositive941)
      (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
      (hs : KWMinimumTarget.ScalarData d) (C : ℝ)
      (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C) (X : KWE3JetCarrier121.E3),
      KWCoreLowerBoundTyped161.Hact d C hB X = 0 →
        KWE3JetCarrier121.realize X =ᵐ[KWA3SliceMeasure.spatialMeasure] 0 := by
  apply KerRealSectorAssemblyStations174.kerreal_1219_of_stations174 hE6 hO4
  intro hReg hA hS d hd hs C hB X hnull
  exact KerRealOriginalSector4Vanishing1644.original_sector4_zero1644
    hReg d hd hs C hB X hnull
end KerRealStationsWithoutOddSix1646
