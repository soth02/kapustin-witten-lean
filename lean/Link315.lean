import H2Model315

/-!
# Link to the 297 consumer: `EndHyp d H2 R0 C2` at the typed `H2` (not an unconstrained map)

`MW43 C2` (named literature import, (c)) plus the named A_E absorption Prop `AEAbsorb` at `(R0, C2)` give the 297
`EndHyp` at `H2 := KWEnergyStepC3H2Model315.H2`, hence `S8Concl d R0 (2 * C2)` by the accepted 297 reduction.
The A_E difference is the zeroth-order multiplier (`Hpt_sub_H2_fun`).
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3H2Model315

open MeasureTheory KWA3StaticSlices

/-- (b) as a function identity. -/
theorem Hpt_sub_H2_fun (d : KWTargetApproximation.Data) (v : SliceCorrection) :
    KWE3HExt146.Hpt d v - H2 v = fun z => multL (dA d z) (dP d z) (v.1 z, v.2 z) :=
  funext (Hpt_sub_H2 d v)

/-- **Named A_E absorption Prop** (084 E-P6/E-A1 at radius `R0`, written, not proved here). -/
def AEAbsorb (d : KWTargetApproximation.Data) (R0 C2 : ℝ) : Prop :=
  ∀ R : ℝ, R0 ≤ R → ∀ (v : SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hm : MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure),
    tsupport (KWA3SliceCore.sliceValue v) ⊆ KWEnergyStepC3S8Lean297.farSet R →
      ∃ hm2 : MemLp (H2 v) 2 KWA3SliceMeasure.spatialMeasure,
        C2 * ‖hm.toLp (KWE3HExt146.Hpt d v) - hm2.toLp (H2 v)‖ ≤ ‖KWE3JetCarrier121.coreElement v hv‖ / 2

/-- The 297 `EndHyp` at the typed model operator. -/
theorem endHyp_H2 (d : KWTargetApproximation.Data) (R0 C2 : ℝ) (hMW : MW43 C2) (hAE : AEAbsorb d R0 C2) :
    KWEnergyStepC3S8Lean297.EndHyp d H2 R0 C2 := by
  intro R hR v hv hm hs
  obtain ⟨hm2, h⟩ := hAE R hR v hv hm hs
  exact ⟨hm2, hMW.2 v hv hm2, h⟩

/-- S8 at `R0` with `C_E = 2 C_2` from MW 4.3 on `H2` and the A_E absorption (297 `S8Concl_of_EndHyp`). -/
theorem S8Concl_of_MW43 (d : KWTargetApproximation.Data) (R0 C2 : ℝ) (hMW : MW43 C2)
    (hAE : AEAbsorb d R0 C2) : KWEnergyStepC3S8Lean297.S8Concl d R0 (2 * C2) :=
  KWEnergyStepC3S8Lean297.S8Concl_of_EndHyp d H2 R0 C2 hMW.1 (endHyp_H2 d R0 C2 hMW hAE)

end KWEnergyStepC3H2Model315
