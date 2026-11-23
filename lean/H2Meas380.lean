import AEAbsorb365

/-!
# H2Meas reduction (job energy-stepc3-h2meas-lean-380)

`H2 v z = slotOp bg2 v z = pack (normalize (orderedRows (bg2.1 z) (bg2.2 z) (v.1 z) (v.2 z)
(sliceJets v.1 z) (sliceJets v.2 z)))` (H2Model315.lean:36,57).  The accepted 365 export keeps the
named Prop `H2Meas` (AEAbsorb365.lean:43).  This module reduces `H2Meas` to three smaller named
leaves, none of which mentions `v`'s support or the data `d`:
* `SlotMapCont`  : the finite-dimensional algebraic row map is continuous (pure algebra);
* `Bg2Meas`      : the two slice-background components of the charge-two model are a.e.-strongly measurable
  for `spatialMeasure`;
* `JetMeas`      : `sliceJets f` is measurable for every continuous slice field `f`.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3H2Model315.H2Meas380

open MeasureTheory KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWStaticKWAlgebra
open KWEnergyStepC3H2Model315

/-- The uncurried row map of `slotOp` (H2Model315.lean:36), including `pack ∘ normalize`. -/
def slotMap (p : Fields × Fields × Fields × Fields × Jets × Jets) : KWA3OutputL2.OutputValue :=
  KWA3OutputL2.pack (KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2))

/-- **Leaf 1 (algebra).** The row map is continuous. -/
def SlotMapCont : Prop := Continuous slotMap

/-- **Leaf 2 (background).** The charge-two slice background is a.e.-strongly measurable for the
half-space measure (the only form consumed; global Borel measurability is stronger and is blocked by the
`Real.log` in `U2` at `z 2 = 0`). -/
def Bg2Meas : Prop :=
  AEStronglyMeasurable bg2.1 spatialMeasure ∧ AEStronglyMeasurable bg2.2 spatialMeasure

/-- The global Borel form implies the leaf. -/
theorem bg2Meas_of_measurable (h1 : Measurable bg2.1) (h2 : Measurable bg2.2) : Bg2Meas :=
  ⟨h1.aestronglyMeasurable, h2.aestronglyMeasurable⟩

/-- **Leaf 3 (jets).** Coordinate jets of a continuous slice field are measurable. -/
def JetMeas : Prop := ∀ f : SliceField, Continuous f → Measurable (sliceJets f)

theorem slotOp_eq_slotMap (bg v : SliceCorrection) (z : SpatialPoint) :
    slotOp bg v z = slotMap (bg.1 z, bg.2 z, v.1 z, v.2 z, sliceJets v.1 z, sliceJets v.2 z) := rfl

theorem sliceCore_continuous (v : SliceCorrection) (hv : SliceCore v) :
    Continuous v.1 ∧ Continuous v.2 := by
  have h : Continuous (sliceValue v) := hv.1.continuous
  exact ⟨h.fst, h.snd⟩

/-- One coordinate derivative of a continuous scalar field is measurable (`measurable_deriv_with_param`). -/
theorem coordDeriv_measurable (g : SpatialPoint → ℝ) (hg : Continuous g) (axis : Fin 3) :
    Measurable (fun z => spatialCoordDeriv g z axis) := by
  unfold spatialCoordDeriv
  have hc : Continuous (Function.uncurry fun (z : SpatialPoint) (s : ℝ) => g (Function.update z axis s)) := by
    fun_prop
  have := measurable_deriv_with_param hc
  exact this.comp (measurable_id.prodMk (measurable_pi_apply axis))

/-- **Leaf 3 proved.** -/
theorem jetMeas : JetMeas := by
  intro f hf
  apply measurable_pi_lambda
  intro axis
  cases axis using Fin.cases with
  | zero => exact measurable_const
  | succ j =>
    apply measurable_pi_lambda; intro i
    apply measurable_pi_lambda; intro k
    exact coordDeriv_measurable (fun q => f q i k) ((continuous_apply k).comp ((continuous_apply i).comp hf)) j

/-- **(b) reduction.** The leaves give `H2Meas` (for every `SliceCore` field). -/
theorem h2Meas_of_leaves (hS : SlotMapCont) (hB : Bg2Meas) (hJ : JetMeas) : AEAbsorb365.H2Meas := by
  intro v hv
  obtain ⟨h1, h2⟩ := sliceCore_continuous v hv
  have hj1 : Measurable (sliceJets v.1) := hJ v.1 h1
  have hj2 : Measurable (sliceJets v.2) := hJ v.2 h2
  have ht : AEStronglyMeasurable (fun z : SpatialPoint =>
      (bg2.1 z, bg2.2 z, v.1 z, v.2 z, sliceJets v.1 z, sliceJets v.2 z)) spatialMeasure :=
    hB.1.prodMk (hB.2.prodMk (h1.measurable.aestronglyMeasurable.prodMk
      (h2.measurable.aestronglyMeasurable.prodMk (hj1.aestronglyMeasurable.prodMk hj2.aestronglyMeasurable))))
  have hEq : H2 v = fun z : SpatialPoint =>
      slotMap (bg2.1 z, bg2.2 z, v.1 z, v.2 z, sliceJets v.1 z, sliceJets v.2 z) :=
    funext fun z => slotOp_eq_slotMap bg2 v z
  rw [hEq]
  exact Continuous.comp_aestronglyMeasurable (g := slotMap) hS ht

/-- `H2Meas` from the two remaining leaves (jets discharged). -/
theorem h2Meas_of_slotMapCont_bg2Meas (hS : SlotMapCont) (hB : Bg2Meas) : AEAbsorb365.H2Meas :=
  h2Meas_of_leaves hS hB jetMeas

/-- **(c) re-export.** `aeAbsorb_of_farDecay` (AEAbsorb365.lean:141) with `hH2` replaced by the leaves. -/
theorem aeAbsorb_of_farDecay_leaves (d : KWTargetApproximation.Data) (R0 C2 η : ℝ)
    (hD : AEAbsorb365.FarDecay d R0 η) (hη : 0 ≤ η) (hC2 : 0 ≤ C2) (hconst : 4 * C2 * η ≤ 1)
    (hS : SlotMapCont) (hB : Bg2Meas) : AEAbsorb d R0 C2 :=
  AEAbsorb365.aeAbsorb_of_farDecay d R0 C2 η hD hη hC2 hconst (h2Meas_of_slotMapCont_bg2Meas hS hB)

end KWEnergyStepC3H2Model315.H2Meas380
