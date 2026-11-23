import KerRealEvenTwoExclusion901
set_option autoImplicit false
noncomputable section
namespace KerRealEvenTwoExclusionConsumer901
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace

theorem even2_zero796
    (hv : VerticalExclusion) (d : Data) (M : ℝ) (hW : WeightBound d.a M (weight d))
    (f : Field) (hH : MemLp ((fun z => (z 2)⁻¹ • proj 1 f z)) 2 spatialMeasure)
    (c : (Fin 2 → ℝ) → PairValue)
    (htr : ∀ᵐ z ∂spatialMeasure,
      pair (co 1 0 f z) (co 1 1 f z) = weight d z • c ![z 0,z 1]) :
    proj 1 f =ᵐ[spatialMeasure] 0 := by
  exact KerRealEvenTwoExclusion901.even2_zero796 hv d M hW f hH c htr

theorem transport_then_zero
    (hv : VerticalExclusion) (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (M : ℝ) (hW : WeightBound d.a M (weight d))
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 1 f)) z = 0)
    (hH : MemLp (fun z => (z 2)⁻¹ • proj 1 f z) 2 spatialMeasure) :
    proj 1 f =ᵐ[spatialMeasure] 0 := by
  obtain ⟨c, hc⟩ := KerRealEvenTwoTransport899.even2_transport796 d hs f hf hker
  have hmem : ∀ᵐ z ∂spatialMeasure, z ∈ spatialH := by
    exact ae_restrict_mem KerRealProjectionAlgebra800.openH.measurableSet
  apply even2_zero796 hv d M hW f hH c
  filter_upwards [hmem] with z hz
  exact hc z hz
end KerRealEvenTwoExclusionConsumer901
