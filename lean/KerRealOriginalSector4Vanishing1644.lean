import KerRealClosedSector4_1641
import KerRealOriginalSector4Bridge1642
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealOriginalSector4Vanishing1644
open KWJoinObjects796 KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology
theorem original_sector4_zero1644
    (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
    (d : Data) (hd : ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (C : ℝ) (hB : BoundOn (Hpt d) C) (X : E3)
    (hnull : KWCoreLowerBoundTyped161.Hact d C hB X = 0) :
    proj 4 (realize X) =ᵐ[spatialMeasure] 0 := by
  obtain ⟨f, hf, he, hE, hker⟩ :=
    KerRealOriginalSector4Bridge1642.sector4_guards1642 hReg d hd hs C hB X hnull
  have hp := KerRealClosedSector4_1641.sector4_zero1641 d hd hs f hf hE hker
  have hm : ∀ᵐ z ∂spatialMeasure, z ∈ spatialH :=
    ae_restrict_mem KerRealProjectionAlgebra800.openH.measurableSet
  filter_upwards [he, hm] with z hez hz
  exact (congrArg (projValue 4) hez).symm.trans (hp z hz)
end KerRealOriginalSector4Vanishing1644
