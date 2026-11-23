import CPhysData
import CPhysConeEnergy

set_option autoImplicit false
open scoped BigOperators
namespace CPhysSourceDensityReindex113

/-- The frozen CPhys363 relabelling of the 24 source coordinates onto the corpus slots:
`k ↦ ((Islot (slot k)).1, (Islot (slot k)).2, fibre k)`. -/
noncomputable def e (k : Fin 24) : Fin 2 × Fin 4 × Fin 3 :=
  ((KWCPhys363.Islot (KWCPhys363.slot k)).1, (KWCPhys363.Islot (KWCPhys363.slot k)).2,
    KWCPhys363.fibre k)

theorem e_bijective : Function.Bijective e := by
  unfold e KWCPhys363.Islot KWCPhys363.slot KWCPhys363.fibre
  decide

/-- Pointwise: each CPhys363 source coordinate is the corpus slice coefficient at `e k`. -/
theorem sourceValue_eq_sliceCoefficient (v : KWA3StaticSlices.SliceCorrection)
    (q : KWA3StaticSlices.SpatialPoint) (k : Fin 24) :
    KWCPhys363.sourceValue v q k = KWCSliceJets.sliceCoefficient v q (e k) := by
  unfold KWCPhys363.sourceValue KWCSliceJets.sliceCoefficient e
  by_cases h : (KWCPhys363.Islot (KWCPhys363.slot k)).1 = 0
  · simp only [h, if_true]
  · simp only [h, if_false]

theorem spatialDensity_eq_source_sum
    (v : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) :
    KWA3SliceEnergy.spatialDensity v z =
      ∑ k : Fin 24,
        ((∑ axis : Fin 3,
            (KWA3StaticSlices.spatialCoordDeriv
              (fun q => KWCPhys363.sourceValue v q k) z axis) ^ 2) +
          (KWCPhys363.sourceValue v z k / z 2) ^ 2) := by
  rw [KWPhysConeEnergy.spatialDensity_slots,
    ← Equiv.sum_comp (Equiv.ofBijective e e_bijective)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hf : (fun q => KWCPhys363.sourceValue v q k)
      = (fun q => KWCSliceJets.sliceCoefficient v q (e k)) :=
    funext (fun q => sourceValue_eq_sliceCoefficient v q k)
  rw [hf, sourceValue_eq_sliceCoefficient]
  rfl

end CPhysSourceDensityReindex113
