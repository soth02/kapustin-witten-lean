import KerRealStationsWithoutOddSix1646
import KerRealEvenSixOriginal209
import KerRealOddFourOriginal175

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealKernelZero228
open MeasureTheory

theorem kerreal_1219_228 :
    ∀ (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
      (hA : KWKerRealSourceBindCore717.IAngular)
      (hS : KerRealPositiveIntervalImports941.SourceISpecPositive941)
      (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
      (hs : KWMinimumTarget.ScalarData d) (C : ℝ)
      (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C) (X : KWE3JetCarrier121.E3),
      KWCoreLowerBoundTyped161.Hact d C hB X = 0 →
        KWE3JetCarrier121.realize X =ᵐ[KWA3SliceMeasure.spatialMeasure] 0 :=
  KerRealStationsWithoutOddSix1646.kerreal_of_remaining_stations1646
    KerRealEvenSixOriginal209.kre6_original209
    KerRealOddFourOriginal175.kro4_original175

end KerRealKernelZero228
