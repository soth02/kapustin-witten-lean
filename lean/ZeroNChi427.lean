import HAO415
import ZeroNMth341

/-!
# Job 427 (ENERGY-STEPC3-ZERON-CHI-Lean): `KWHAO415.ZeroNChi d` for every `d`, and `AOTyped d` from
`ScalarData d` and `WindowChi d` alone

* (b) slot identity `KWSeam407.gSlot θ = KWZeroNMth341.gth θ` for every `θ` (definitional; in particular at
  `thetaChi d c ρ hρ hrf`), hence `KWHAO415.MChi = KWMTheta307.Mth d thetaChi (gth thetaChi)`;
* (c) `ZeroNChi d` from 341 `ZeroN_Mth_of_contDiff` at `θ := thetaChi` with 407 `thetaChi_contDiff`;
  export `AOTyped d` through 415 `aoTyped_chiD`.
No `maxHeartbeats` option anywhere.
-/

set_option autoImplicit false

noncomputable section

namespace KWZeroNChi427

open KWA3StaticSlices KWMargin378 KWChiD407

/-- (b) slot identity at every phase (R-415-GSLOT). -/
theorem gSlot_eq_gth (θ : SpatialPoint → ℝ) : KWSeam407.gSlot θ = KWZeroNMth341.gth θ := rfl

/-- (b) at the 407 cutoff phase. -/
theorem gSlot_thetaChi (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) :
    KWSeam407.gSlot (thetaChi d c ρ hρ hrf) = KWZeroNMth341.gth (thetaChi d c ρ hρ hrf) :=
  gSlot_eq_gth _

/-- 415's multiplier is 341's `Mth` at the 323 slot. -/
theorem MChi_eq (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) :
    KWHAO415.MChi d c ρ hρ hrf =
      KWMTheta307.Mth d (thetaChi d c ρ hρ hrf) (KWZeroNMth341.gth (thetaChi d c ρ hρ hrf)) := by
  unfold KWHAO415.MChi
  rw [gSlot_thetaChi]

/-- (c) the 415 named Prop `ZeroNChi d`, for every `d`. -/
theorem zeroNChi (d : KWTargetApproximation.Data) : KWHAO415.ZeroNChi d := by
  intro c ρ hρ hrf dD
  rw [MChi_eq]
  exact KWZeroNMth341.ZeroN_Mth_of_contDiff d (disk c ρ) dD (thetaChi d c ρ hρ hrf)
    (thetaChi_contDiff d c ρ hρ hrf)

/-- (c) consumer export: 245 `AOTyped d` with only `ScalarData d` and `WindowChi d` named. -/
theorem aoTyped_of_windowChi (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (hW : KWHAO415.WindowChi d) : KWEnergyStepC3S11Lean245.AOTyped d :=
  KWHAO415.aoTyped_chiD d hsd hW (zeroNChi d)

end KWZeroNChi427
