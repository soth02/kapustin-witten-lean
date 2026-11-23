import CPhysData
import CSliceJets

set_option autoImplicit false
namespace CPhysSourceValueSmooth114
theorem sourceValue_eq_sliceCoefficient
    (v : KWA3StaticSlices.SliceCorrection) (q : KWA3StaticSlices.SpatialPoint)
    (k : Fin 24) :
    KWCPhys363.sourceValue v q k =
      KWCSliceJets.sliceCoefficient v q
        ((KWCPhys363.Islot (KWCPhys363.slot k)).1,
          (KWCPhys363.Islot (KWCPhys363.slot k)).2, KWCPhys363.fibre k) := by
  unfold KWCPhys363.sourceValue KWCSliceJets.sliceCoefficient
  split_ifs <;> rfl
theorem sourceValue_differentiable
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (k : Fin 24) :
    Differentiable ℝ
      (fun q : KWA3StaticSlices.SpatialPoint => KWCPhys363.sourceValue v q k) := by
  have hfun : (fun q : KWA3StaticSlices.SpatialPoint => KWCPhys363.sourceValue v q k) =
      fun q => KWCSliceJets.sliceCoefficient v q
        ((KWCPhys363.Islot (KWCPhys363.slot k)).1,
          (KWCPhys363.Islot (KWCPhys363.slot k)).2, KWCPhys363.fibre k) :=
    funext fun q => sourceValue_eq_sliceCoefficient v q k
  rw [hfun]
  exact (KWCSliceJets.sliceCoefficient_core v hv _).1.differentiable (by simp)
end CPhysSourceValueSmooth114
