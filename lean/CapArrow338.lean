import CapFibre333

set_option autoImplicit false
noncomputable section
open Set KWStaticKWAlgebra KWOperatorConjugation KWAlignedAugmentedSource
open KWA3StaticSlices KWA3OutputL2 KWA3TransverseSymmetry

namespace KWCapArrow338

theorem potential_eq_fibre (d : KWTargetApproximation.Data) (x : SpatialPoint)
    (u : Value) :
    potential d x u = KWCapBound333.fibre
      ((staticSliceBackground d).1 x) ((staticSliceBackground d).2 x) u := rfl

/-- The ascription belongs to the product body; the enclosing map has an arrow type. -/
theorem background_pair_continuousOn (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (u : Value) :
    ContinuousOn
      (fun x : SpatialPoint =>
        ((((staticSliceBackground d).1 x, (staticSliceBackground d).2 x), u) :
          (Fields × Fields) × Value)) KWA3SliceCore.spatialH := by
  obtain ⟨hA, hP⟩ := KWBgSmooth258.smooth_from_scalar d hs
  exact (hA.continuousOn.prodMk hP.continuousOn).prodMk continuousOn_const

theorem potential_continuousOn (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (u : Value) :
    ContinuousOn (fun x : SpatialPoint => potential d x u)
      KWA3SliceCore.spatialH := by
  have hf := KWCapBound333.fibre_continuous.comp_continuousOn
    (background_pair_continuousOn d hs u)
  exact hf

theorem potential_coordinate_continuousOn (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (u : Value) (r : Fin 8) (k : Fin 3) :
    ContinuousOn (fun x : SpatialPoint => potential d x u r k)
      KWA3SliceCore.spatialH :=
  (continuous_apply k).comp_continuousOn
    ((continuous_apply r).comp_continuousOn (potential_continuousOn d hs u))

end KWCapArrow338
