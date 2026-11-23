import KerRealOriginalE3EvenTwo905
import KerRealAllSectorsZero804
import KerRealPositiveIntervalImports941

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory

namespace KerRealSectorAssemblyStations174

theorem kerreal_1219_of_stations174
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
    (hO6 : ∀ (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
      (hA : KWKerRealSourceBindCore717.IAngular)
      (hS : KerRealPositiveIntervalImports941.SourceISpecPositive941)
      (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
      (hs : KWMinimumTarget.ScalarData d) (C : ℝ)
      (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C) (X : KWE3JetCarrier121.E3),
      KWCoreLowerBoundTyped161.Hact d C hB X = 0 →
        KWJoinObjects796.proj (4 : Fin 5) (KWE3JetCarrier121.realize X)
          =ᵐ[KWA3SliceMeasure.spatialMeasure] 0) :
    ∀ (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
      (hA : KWKerRealSourceBindCore717.IAngular)
      (hS : KerRealPositiveIntervalImports941.SourceISpecPositive941)
      (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
      (hs : KWMinimumTarget.ScalarData d) (C : ℝ)
      (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C) (X : KWE3JetCarrier121.E3),
      KWCoreLowerBoundTyped161.Hact d C hB X = 0 →
        KWE3JetCarrier121.realize X =ᵐ[KWA3SliceMeasure.spatialMeasure] 0 := by
  intro hReg hA hS d hd hs C hB X hnull
  have h2 := hE6 hReg hA hS d hd hs C hB X hnull
  have h3 := hO4 hReg d hd hs C hB X hnull
  have h4 := hO6 hReg hA hS d hd hs C hB X hnull
  have hr := KerRealA1Completion875.smoothRepresentative_of_interiorRegularity hReg
  have h0 := KerRealOriginalE3TypeIZero896.typeI_zero796 hr
    KerRealSeamA1A4743.cutoffEnergy d hd hs C hB X hnull
  have h1 := KerRealOriginalE3EvenTwo905.original_even_two_zero hReg d hd hs C hB X hnull
  exact KerRealAllSectorsZero804.all_sectors_zero796 (KWE3JetCarrier121.realize X)
    (fun s => by fin_cases s <;> assumption)

end KerRealSectorAssemblyStations174
