import Grad398
import IntGrad377

/-!
# Job 398: the `MultBound (Mθ)` row at `θ_D`, `gθ_D`, `L = 2√2/m`, through 378's adapter `multBound_of_disk`

`ThetaBranch`/`GBound` are discharged (Theta398/Grad398).  `hfin`/`hig` are fed from 377's accepted
`intGrad081_of_gt231_eps` exactly as the reviewer's `rq1_seam` (RProbe377.lean:20-31): `hfin := hgeo.1`, no new binder.
Remaining named binders: `D ⊆ Dp`, `hs`, `CT ≤ C`, `GT231`, `RGeo`, `RData`, `RPde`, `RTime`, `hε0`, `hε1`.
No `maxHeartbeats` option.
-/

set_option autoImplicit false

noncomputable section

namespace KWJoin398

open KWA3StaticSlices KWHEntAtoms348 KWH081L357 KWHGradGT313 KWIntGrad377 KWR3Grad360 KWMargin378
  KWTheta398 KWGrad398

/-- (c) at an explicit disk: 378's `multBound_of_disk` at the new objects `θ_D`, `gθ_D`, `L = 2√2/m`. -/
theorem multBound_thetaD_disk (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ))
    (Dp : Set (ℝ × ℝ)) (r C : ℝ) (hD : disk c ρ ⊆ Dp)
    (hs : ∀ z ∈ strip (disk c ρ) r, DifferentiableAt ℝ d.scalar (z 0, z 1, z 2))
    (hC : CT ≤ C) (hGT : GT231) (hgeo : RGeo d (disk c ρ) Dp r) (hdata : RData d Dp) (hpde : RPde d Dp)
    (htime : RTime d)
    (hε0 : 0 ≤ (1 + C) * eta d Dp (5 * r / 4)) (hε1 : (1 + C) * eta d Dp (5 * r / 4) ≤ 1) :
    KWEnergyStepC3WDNorm265.MultBound (disk c ρ) r
      (24 * (2 * ((1 + C) * eta d Dp (5 * r / 4)) +
        (2 / margin d c ρ + 2 * Real.sqrt 2 / margin d c ρ) * r))
      (KWMTheta307.Mth d (thetaD d c) (gD d c)) := by
  have hm := margin_pos d c ρ hρ hrf
  obtain ⟨h1, h2⟩ := factor_ne_of_margin d c ρ hρ hm
  exact multBound_of_disk d hsd c ρ hρ hrf Dp r (thetaD d c) (gD d c) C (2 * Real.sqrt 2 / margin d c ρ) hD hs
    hgeo.1 (intGrad081_of_gt231_eps d (disk c ρ) Dp C r hC hGT hgeo hdata hpde htime hε1) hε0 hε1
    (div_nonneg (by positivity) hm.le) (fun z _ => branch_at d c z h1 h2) (gBound_disk d c ρ hρ hrf r)

/-- (c) from `diskD1 d D` (`ScalarData d` construction-only): the HEnt/MultBound row at `θ_D`, `gθ_D`. -/
theorem multBound_thetaD_diskD1 (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (D : Set (ℝ × ℝ)) (hdisk : KWEnergyStepC3S11Lean245.diskD1 d D) :
    ∃ (c : ℝ × ℝ) (ρ : ℝ), 0 < ρ ∧ D = disk c ρ ∧ 0 < margin d c ρ ∧
      ∀ (Dp : Set (ℝ × ℝ)) (r C : ℝ), D ⊆ Dp →
        (∀ z ∈ strip D r, DifferentiableAt ℝ d.scalar (z 0, z 1, z 2)) → CT ≤ C → GT231 →
        RGeo d D Dp r → RData d Dp → RPde d Dp → RTime d →
        0 ≤ (1 + C) * eta d Dp (5 * r / 4) → (1 + C) * eta d Dp (5 * r / 4) ≤ 1 →
        KWEnergyStepC3WDNorm265.MultBound D r
          (24 * (2 * ((1 + C) * eta d Dp (5 * r / 4)) +
            (2 / margin d c ρ + 2 * Real.sqrt 2 / margin d c ρ) * r))
          (KWMTheta307.Mth d (thetaD d c) (gD d c)) := by
  obtain ⟨hrf, c, ρ, hρ, rfl⟩ := hdisk
  exact ⟨c, ρ, hρ, rfl, margin_pos d c ρ hρ hrf, fun Dp r C hD hs hC hGT hgeo hdata hpde htime hε0 hε1 =>
    multBound_thetaD_disk d hsd c ρ hρ hrf Dp r C hD hs hC hGT hgeo hdata hpde htime hε0 hε1⟩

/-- (c), card-literal form: 378's `multBound_of_diskD1` binders with (b) discharged at `θ_D`, `gθ_D`,
`L = 2√2/m`; only `D ⊆ Dp`, `hs`, `EtaFinite`, `IntGrad081` and the `ε` binders remain. -/
theorem multBound_thetaD_diskD1_card (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (D : Set (ℝ × ℝ)) (hdisk : KWEnergyStepC3S11Lean245.diskD1 d D) :
    ∃ (c : ℝ × ℝ) (ρ : ℝ), 0 < ρ ∧ D = disk c ρ ∧ 0 < margin d c ρ ∧
      ∀ (Dp : Set (ℝ × ℝ)) (r C : ℝ), D ⊆ Dp →
        (∀ z ∈ strip D r, DifferentiableAt ℝ d.scalar (z 0, z 1, z 2)) → EtaFinite d Dp r →
        IntGrad081 d D Dp C r → 0 ≤ (1 + C) * eta d Dp (5 * r / 4) → (1 + C) * eta d Dp (5 * r / 4) ≤ 1 →
        KWEnergyStepC3WDNorm265.MultBound D r
          (24 * (2 * ((1 + C) * eta d Dp (5 * r / 4)) +
            (2 / margin d c ρ + 2 * Real.sqrt 2 / margin d c ρ) * r))
          (KWMTheta307.Mth d (thetaD d c) (gD d c)) := by
  obtain ⟨hrf, c, ρ, hρ, rfl⟩ := hdisk
  have hm := margin_pos d c ρ hρ hrf
  obtain ⟨h1, h2⟩ := factor_ne_of_margin d c ρ hρ hm
  exact ⟨c, ρ, hρ, rfl, hm, fun Dp r C hD hs hfin hig hε0 hε1 =>
    multBound_of_disk d hsd c ρ hρ hrf Dp r (thetaD d c) (gD d c) C (2 * Real.sqrt 2 / margin d c ρ) hD hs hfin
      hig hε0 hε1 (div_nonneg (by positivity) hm.le) (fun z _ => branch_at d c z h1 h2) (gBound_disk d c ρ hρ hrf r)⟩

end KWJoin398
