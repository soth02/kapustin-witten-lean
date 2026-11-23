import H2Meas380
import SlotMap380

/-!
# Final380: `H2Meas` from the single remaining leaf `Bg2Meas`, and the 365 export without `hH2`

`SlotMapCont` is discharged by `SlotMap380.slotMap_continuous`, `JetMeas` by `H2Meas380.jetMeas`.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3H2Model315.Final380

open KWEnergyStepC3H2Model315 KWEnergyStepC3H2Model315.H2Meas380

theorem slotMapCont : SlotMapCont := SlotMap380.slotMap_continuous

/-- **(b)** `H2Meas` from the background leaf alone. -/
theorem h2Meas_of_bg2Meas (hB : Bg2Meas) : AEAbsorb365.H2Meas :=
  h2Meas_of_slotMapCont_bg2Meas slotMapCont hB

/-- **(c)** `aeAbsorb_of_farDecay` (AEAbsorb365.lean:141) with `hH2 : H2Meas` replaced by `Bg2Meas`
(a `v`-independent, `d`-independent statement about the explicit charge-two background). -/
theorem aeAbsorb_of_farDecay_bg2 (d : KWTargetApproximation.Data) (R0 C2 η : ℝ)
    (hD : AEAbsorb365.FarDecay d R0 η) (hη : 0 ≤ η) (hC2 : 0 ≤ C2) (hconst : 4 * C2 * η ≤ 1)
    (hB : Bg2Meas) : AEAbsorb d R0 C2 :=
  AEAbsorb365.aeAbsorb_of_farDecay d R0 C2 η hD hη hC2 hconst (h2Meas_of_bg2Meas hB)

/-- **(c)** The S8 conclusion (AEAbsorb365.lean:183) with `hH2` replaced by `Bg2Meas`. -/
theorem S8Concl_of_MW43_farDecay_bg2 (d : KWTargetApproximation.Data) (R0 C2 η : ℝ) (hMW : MW43 C2)
    (hD : AEAbsorb365.FarDecay d R0 η) (hη : 0 ≤ η) (hconst : 4 * C2 * η ≤ 1) (hB : Bg2Meas) :
    KWEnergyStepC3S8Lean297.S8Concl d R0 (2 * C2) :=
  AEAbsorb365.S8Concl_of_MW43_farDecay d R0 C2 η hMW hD hη hconst (h2Meas_of_bg2Meas hB)

end KWEnergyStepC3H2Model315.Final380
