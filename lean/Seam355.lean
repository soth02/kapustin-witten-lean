import Anchor355

/-!
# Job 355: the actual seam `Hpt - knotHOutN` after R-JET

With R-JET the two outputs share one head (`pack ∘ normalize ∘ orderedRows`) AND the same values and jets
(the 060 ones); they differ only in the background slot (`staticSliceBackground d` vs `knotA p, knotPhi p`).
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S10RJet355

open KWA3StaticSlices KWStaticKWAlgebra KWAngularOperator KWKnotModel110
open KWPrincipalSymbol KWOperatorConjugation KWA3OutputL2 KWAlignedAugmentedSource KWEnergyStepC3S10N349
open KWEnergyStepC3S10N349.FirstTest

/-- `knotHOutN` rewritten in the 060 values and jets (R-JET). -/
theorem knotHOutN_sliceJets (p : ℝ) (v : SliceCorrection) (z : SpatialPoint) :
    knotHOutN p v z = pack (KWA3StaticTimeSplit.normalize (orderedRows (knotA p z) (knotPhi p z)
      (v.1 z) (v.2 z) (sliceJets v.1 z) (sliceJets v.2 z))) := by
  rw [KWEnergyStepC3S10N349.FirstTest.knotHOutN_orderedRows, ← jet_a, ← jet_b, ← val_a, ← val_b]

/-- **Seam after R-JET**: `Hpt d v z - knotHOutN p v z` is the difference of two `orderedRows` arrays with
IDENTICAL values `v.1 z, v.2 z` and IDENTICAL jets `sliceJets v.1 z, sliceJets v.2 z`; only the background differs. -/
theorem seam_same_jets (d : KWTargetApproximation.Data) (p : ℝ) (v : SliceCorrection) (z : SpatialPoint) :
    KWE3HExt146.Hpt d v z - knotHOutN p v z
      = pack (KWA3StaticTimeSplit.normalize (orderedRows ((staticSliceBackground d).1 z)
            ((staticSliceBackground d).2 z) (v.1 z) (v.2 z) (sliceJets v.1 z) (sliceJets v.2 z)))
        - pack (KWA3StaticTimeSplit.normalize (orderedRows (knotA p z) (knotPhi p z)
            (v.1 z) (v.2 z) (sliceJets v.1 z) (sliceJets v.2 z))) := by
  rw [hpt_unfold_349, knotHOutN_sliceJets]

/-- The seam at `SliceCore` fields and the knot centers (the consumer's form). -/
theorem seam_same_jets_center (d : KWTargetApproximation.Data) (j : Fin 2) (v : SliceCorrection)
    (_hv : KWA3SliceCore.SliceCore v) (z : SpatialPoint) :
    KWE3HExt146.Hpt d v z - knotHOutN (KWTargetApproximation.center d j) v z
      = pack (KWA3StaticTimeSplit.normalize (orderedRows ((staticSliceBackground d).1 z)
            ((staticSliceBackground d).2 z) (v.1 z) (v.2 z) (sliceJets v.1 z) (sliceJets v.2 z)))
        - pack (KWA3StaticTimeSplit.normalize (orderedRows (knotA (KWTargetApproximation.center d j) z)
            (knotPhi (KWTargetApproximation.center d j) z) (v.1 z) (v.2 z) (sliceJets v.1 z) (sliceJets v.2 z))) :=
  seam_same_jets d _ v z

end KWEnergyStepC3S10RJet355
