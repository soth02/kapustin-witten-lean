import FirstTest349

/-!
# Job energy-stepc3-s10-rjet-lean-355 (ENERGY-STEPC3-S10-RJET-Lean): R-JET in Lean

(a) The 060 slice jets (`KWA3StaticSlices.sliceJets`, built from `spatialCoordDeriv`, A3StaticSlices.lean:74-76)
equal the 015 jets in the 060 layout (`KWEnergyStepC3S10N349.FirstTest.jetsA/jetsB`, from `partialA/partialB`,
i.e. `derivAt`, OutputNormalization.lean:43-49), and the 060 values `v.1 z`, `v.2 z` equal the 015 values
`aAt v z`, `bAt v z` (`valueAt`, OutputNormalization.lean:34-39).  All four identities hold for every
`SliceCorrection v` (no regularity is used); the `SliceCore` forms are corollaries.
Nothing is restated: the definitions are imported from the accepted modules.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S10RJet355

open KWA3StaticSlices KWAngularOperator KWEnergyStepC3S10N349.FirstTest

/-- R-JET value, `a`-side: `v.1 z = aAt v z`. -/
theorem val_a (v : SliceCorrection) (z : SpatialPoint) : v.1 z = aAt v z := by
  funext i k
  rfl

/-- R-JET value, `b`-side: `v.2 z = bAt v z`. -/
theorem val_b (v : SliceCorrection) (z : SpatialPoint) : v.2 z = bAt v z := by
  funext i k
  rfl

/-- R-JET jets, `a`-side, one axis at a time (axis `0` is the static time row, both sides `0`). -/
theorem jet_a_axis (v : SliceCorrection) (z : SpatialPoint) (i : Fin 4) :
    sliceJets v.1 z i = jetsA v z i := by
  funext l k
  fin_cases i <;> rfl

/-- R-JET jets, `b`-side, one axis at a time. -/
theorem jet_b_axis (v : SliceCorrection) (z : SpatialPoint) (i : Fin 4) :
    sliceJets v.2 z i = jetsB v z i := by
  funext l k
  fin_cases i <;> rfl

/-- **R-JET (a)**, `a`-side: `sliceJets v.1 z = jetsA v z`. -/
theorem jet_a (v : SliceCorrection) (z : SpatialPoint) : sliceJets v.1 z = jetsA v z :=
  funext (jet_a_axis v z)

/-- **R-JET (a)**, `b`-side: `sliceJets v.2 z = jetsB v z`. -/
theorem jet_b (v : SliceCorrection) (z : SpatialPoint) : sliceJets v.2 z = jetsB v z :=
  funext (jet_b_axis v z)

/-- **R-JET on SliceCore** (the card's form): all four identities at a `SliceCore` field. -/
theorem rjet (v : SliceCorrection) (_hv : KWA3SliceCore.SliceCore v) (z : SpatialPoint) :
    sliceJets v.1 z = jetsA v z ∧ v.1 z = aAt v z ∧ sliceJets v.2 z = jetsB v z ∧ v.2 z = bAt v z :=
  ⟨jet_a v z, val_a v z, jet_b v z, val_b v z⟩

end KWEnergyStepC3S10RJet355
