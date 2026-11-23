import KerRealOriginalSmoothValue870
import KerRealHptPointwiseImporter873

set_option autoImplicit false
noncomputable section
open scoped ContDiff ENNReal

namespace KerRealA1Completion875
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets
open KWSequential713 KWE3JetCarrier121 MeasureTheory

/-- Assemble all six original A1 clauses at one and the same decoded field.
The only retained outer premise is the original interior regularity import. -/
theorem smoothRepresentative_of_interiorRegularity
    (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity) :
    KWSequential713.SmoothRepresentative := by
  intro d hd hs C hB X hnull
  obtain ⟨g, hg, he⟩ :=
    KerRealOriginalSmoothValue870.smooth_value_of_original_null hReg d hd hs C hB X hnull
  have hj := KerRealStep5RowA1SmoothRepresentative784.jet_agreement_of_smooth_value
    X g hg he
  obtain ⟨hi, hn⟩ :=
    KerRealSeamA1A4743.representative_energy_of_jet X (decode g) hj
  refine ⟨decode g,
    KerRealStep5RowA1SmoothRepresentative784.smooth_decode g hg, ?_, hj, hi, hn, ?_⟩
  · simpa only [KerRealStep5RowA1SmoothRepresentative784.value_decode] using he
  · exact KerRealHptInteriorContinuity873.Hpt_pointwise_zero_decode_of_jet
      d hd hs C hB X hnull g hg hj

end KerRealA1Completion875

-- Extend the original namespace; never replace the original accepted module.
namespace KerRealStep5RowA1SmoothRepresentative784
theorem smoothRepresentative_of_interiorRegularity
    (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity) :
    KWSequential713.SmoothRepresentative :=
  KerRealA1Completion875.smoothRepresentative_of_interiorRegularity hReg
end KerRealStep5RowA1SmoothRepresentative784
