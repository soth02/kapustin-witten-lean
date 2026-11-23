import A3TransverseSymmetry
import E3HExt146
import LeafOStatement

/-! Exact pointwise bridges for the P_int energy consumer.
No domain, regularity, PDE or datum-validity hypotheses are added. -/
set_option autoImplicit false
noncomputable section
namespace KWPintSplit

open KWA3StaticSlices KWA3TransverseSymmetry KWA3OutputL2
open KWAlignedAugmentedSource

/-- Reuse the existing Value-level packing additivity; no coordinate proof. -/
theorem pack_add (x y : Value) : pack (x + y) = pack x + pack y :=
  KWE3HExt146.pack_add x y

/-- Actual Hpt, at every point including height zero, with the literal row signs. -/
theorem hpt_split (d : KWTargetApproximation.Data) (v : SliceCorrection)
    (z : SpatialPoint) :
    KWE3HExt146.Hpt d v z =
      pack (potential d z (fieldValue (v.1 z) (v.2 z))) +
      pack (KWA3StaticTimeSplit.normalize
        (KWPrincipalSymbol.orderedRows 0 0 0 0 (sliceJets v.1 z) (sliceJets v.2 z))) := by
  unfold KWE3HExt146.Hpt
  rw [actual_transverse_potential_split, pack_add]

/-- The Euclidean24 norm agrees with the field-value density, not the Pi norm. -/
theorem value_norm_sq (v : SliceCorrection) (z : SpatialPoint) :
    ‖pack (fieldValue (v.1 z) (v.2 z))‖ ^ 2 = KWLeafO112.valueDensity v z := by
  rw [pack_norm_sq]
  simp [density, fieldValue, KWLeafO112.valueDensity, Fin.sum_univ_succ]
  <;> ring

/-- Outside the closed support the literal stacked value is zero. -/
theorem value_zero_off_support (v : SliceCorrection) (z : SpatialPoint)
    (hz : z ∉ tsupport (KWA3SliceCore.sliceValue v)) :
    fieldValue (v.1 z) (v.2 z) = 0 := by
  have hzero : KWA3SliceCore.sliceValue v z = 0 :=
    image_eq_zero_of_nmem_tsupport hz
  have ha : v.1 z = 0 := congrArg Prod.fst hzero
  have hb : v.2 z = 0 := congrArg Prod.snd hzero
  rw [ha, hb]
  ext r k
  fin_cases r <;> rfl

end KWPintSplit
