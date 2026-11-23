import KerRealHptInteriorContinuity873

set_option autoImplicit false
noncomputable section
open scoped ContDiff ENNReal
namespace KerRealHptInteriorContinuity873
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets
open KWSequential713 KWE3JetCarrier121
open MeasureTheory

/-- Exactly the hc application of the bound 784 supplier. Every other original
binder, including the actual-jet agreement, remains explicit. -/
theorem Hpt_pointwise_zero_decode_of_jet (d : KWTargetApproximation.Data)
    (hd : KWTargetApproximation.ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (C : ℝ) (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C) (X : E3)
    (hX : KWCoreLowerBoundTyped161.Hact d C hB X = 0)
    (g : SpatialPoint → FieldValue)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH)
    (hj : (fun z => sliceEnergyJet (decode g) z) =ᵐ[spatialMeasure]
      (fun z => (X : SliceJetL2) z)) :
    ∀ z ∈ spatialH, KWE3HExt146.Hpt d (decode g) z = 0 := by
  exact KerRealStep5RowA1SmoothRepresentative784.Hpt_pointwise_zero_of_jet
    d C hB X hX (decode g) hj (Hpt_decode_continuousOn d hd hs g hg)

end KerRealHptInteriorContinuity873
