import AnalyticShapes713
import E3WeakGrad186

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter

-- KerReal step-5 row A0.WeakJet (census kerreal-census-773-86f8b8, PRINTS.txt:2-10).
-- Target: the closed Prop below with NO binders; its pp.fullNames print must equal the census literal of KWSequential713.WeakJet.
namespace KerRealStep5RowA0WeakJet776

theorem weakJet : KWSequential713.WeakJet := by
  intro X i j φ hφ hcompact hsupport
  have htest : KWE3WeakForm122.IsTestOn KWA3SliceCore.spatialH φ :=
    ⟨hφ, hcompact, hsupport⟩
  calc
    _ = ∫ z, (X : KWCSliceJets.SliceJetL2) z (0, i) *
        (z 2 * KWA3StaticSlices.spatialCoordDeriv φ z j)
        ∂KWA3SliceMeasure.spatialMeasure := by
      apply integral_congr_ae
      filter_upwards [KWE3WeakGrad186.realize_comp_ae X i] with z hz
      rw [hz]
      ring
    _ = _ := KWE3WeakGrad186.E3_pair X i φ htest j

end KerRealStep5RowA0WeakJet776
