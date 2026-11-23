import HTheta407
import MTheta307

/-!
# Job 415 (ENERGY-STEPC3-HAO-CHID-Lean): the H-AO row at the 407 cutoff `thetaChi`

The multiplier row `MultBound (Mth d thetaChi (gSlot thetaChi))` is obtained at an explicit disk from 378's
`multBound_of_disk` with 407's `thetaChi_rows` (the proof of `KWSeam407.multBound_cutoff_diskD1` without its
existential, since `thetaChi d c ρ hρ hrf` is the `χ`-form with `χ := chiD d c ρ hρ hrf`).  The H-AO row is
stated with 265's normalize-corrected `WDn` (`HAOn`), the row consumed by 265 `AOTyped_of_Z`; 253's `HAO`
pairs `Hpt` rows with un-normalized `H0Rows` rows (265 `WDn_eq_WD`).  Named: the multiplier identification
`ZeroN` at `thetaChi` (one Prop, `ZeroNChi`), the 377/398 binders and the smallness window (`WindowChi`).
-/

set_option autoImplicit false

noncomputable section

namespace KWHAO415

open KWA3StaticSlices KWHEntAtoms348 KWH081L357 KWHGradGT313 KWIntGrad377 KWR3Grad360 KWMargin378
  KWTheta398 KWGrad398 KWSeam407 KWChiD407

/-- The 398 multiplication constant at height `r`, cutoff constant `C`, outer disk `Dp`. -/
def kappa (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (Dp : Set (ℝ × ℝ)) (r C : ℝ) : ℝ :=
  24 * (2 * ((1 + C) * eta d Dp (5 * r / 4)) + (2 / margin d c ρ + 2 * Real.sqrt 2 / margin d c ρ) * r)

/-- The gauged multiplier at the 407 cutoff phase. -/
def MChi (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) :
    SpatialPoint → ((Fin 4 → Fin 3 → ℝ) × (Fin 4 → Fin 3 → ℝ)) →ₗ[ℝ] (Fin 8 → Fin 3 → ℝ) :=
  KWMTheta307.Mth d (thetaChi d c ρ hρ hrf) (gSlot (thetaChi d c ρ hρ hrf))

/-- (b) multiplier row at an explicit disk and at `thetaChi` (377/398 binders as in `multBound_cutoff_diskD1`). -/
theorem multBound_chiD (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ))
    (Dp : Set (ℝ × ℝ)) (r C : ℝ) (hD : disk c ρ ⊆ Dp)
    (hs : ∀ z ∈ strip (disk c ρ) r, DifferentiableAt ℝ d.scalar (z 0, z 1, z 2))
    (hC : CT ≤ C) (hGT : GT231) (hgeo : RGeo d (disk c ρ) Dp r) (hdata : RData d Dp) (hpde : RPde d Dp)
    (htime : RTime d)
    (hε0 : 0 ≤ (1 + C) * eta d Dp (5 * r / 4)) (hε1 : (1 + C) * eta d Dp (5 * r / 4) ≤ 1) :
    KWEnergyStepC3WDNorm265.MultBound (disk c ρ) r (kappa d c ρ Dp r C) (MChi d c ρ hρ hrf) := by
  have hm := margin_pos d c ρ hρ hrf
  obtain ⟨hTB, hGB⟩ := thetaChi_rows d c ρ hρ hrf r
  exact multBound_of_disk d hsd c ρ hρ hrf Dp r _ _ C (2 * Real.sqrt 2 / margin d c ρ) hD hs
    hgeo.1 (intGrad081_of_gt231_eps d (disk c ρ) Dp C r hC hGT hgeo hdata hpde htime hε1) hε0 hε1
    (div_nonneg (by positivity) hm.le) hTB hGB

theorem kappa_nonneg (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) (Dp : Set (ℝ × ℝ)) (r C : ℝ) (hr : 0 ≤ r)
    (hε0 : 0 ≤ (1 + C) * eta d Dp (5 * r / 4)) : 0 ≤ kappa d c ρ Dp r C := by
  have hm := margin_pos d c ρ hρ hrf
  unfold kappa
  have h1 : 0 ≤ 2 / margin d c ρ + 2 * Real.sqrt 2 / margin d c ρ := by positivity
  have h2 : 0 ≤ (2 / margin d c ρ + 2 * Real.sqrt 2 / margin d c ρ) * r := mul_nonneg h1 hr
  linarith

/-- Named (i-) Prop: the multiplier identification (265 `ZeroN`, statement (1)) at `thetaChi`, `MChi`. -/
def ZeroNChi (d : KWTargetApproximation.Data) : Prop :=
  ∀ (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) (dD : ℝ),
    KWEnergyStepC3WDNorm265.ZeroN d (disk c ρ) dD (thetaChi d c ρ hρ hrf) (MChi d c ρ hρ hrf)

/-- Named binders: per disk, a height `r`, outer disk `Dp`, constant `C` with the 377/398 binders, the `ε`
binders and the smallness window `2√5 κ ≤ 1` (the Lean form of 346 NC-c). -/
def WindowChi (d : KWTargetApproximation.Data) : Prop :=
  ∀ (c : ℝ × ℝ) (ρ : ℝ), 0 < ρ → KWEnergyStepC3S11Lean245.rootFree d (disk c ρ) →
    ∃ (Dp : Set (ℝ × ℝ)) (r C : ℝ), 0 < r ∧ disk c ρ ⊆ Dp ∧
      (∀ z ∈ strip (disk c ρ) r, DifferentiableAt ℝ d.scalar (z 0, z 1, z 2)) ∧
      CT ≤ C ∧ GT231 ∧ RGeo d (disk c ρ) Dp r ∧ RData d Dp ∧ RPde d Dp ∧ RTime d ∧
      0 ≤ (1 + C) * eta d Dp (5 * r / 4) ∧ (1 + C) * eta d Dp (5 * r / 4) ≤ 1 ∧
      2 * Real.sqrt 5 * kappa d c ρ Dp r C ≤ 1

/-- (b) `HAOn` (H-AO row with `WDn`) at `thetaChi` on an explicit disk. -/
theorem hAOn_chiD (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ))
    (Dp : Set (ℝ × ℝ)) (r C : ℝ) (hr : 0 < r) (hD : disk c ρ ⊆ Dp)
    (hs : ∀ z ∈ strip (disk c ρ) r, DifferentiableAt ℝ d.scalar (z 0, z 1, z 2))
    (hC : CT ≤ C) (hGT : GT231) (hgeo : RGeo d (disk c ρ) Dp r) (hdata : RData d Dp) (hpde : RPde d Dp)
    (htime : RTime d)
    (hε0 : 0 ≤ (1 + C) * eta d Dp (5 * r / 4)) (hε1 : (1 + C) * eta d Dp (5 * r / 4) ≤ 1)
    (hwin : 2 * Real.sqrt 5 * kappa d c ρ Dp r C ≤ 1)
    (hZ : KWEnergyStepC3WDNorm265.ZeroN d (disk c ρ) r (thetaChi d c ρ hρ hrf) (MChi d c ρ hρ hrf)) :
    KWEnergyStepC3WDNorm265.HAOn d (disk c ρ) r (thetaChi d c ρ hρ hrf) (kappa d c ρ Dp r C) :=
  KWEnergyStepC3WDNorm265.HAOn_of_zeroN d (disk c ρ) r _ _
    (kappa_nonneg d c ρ hρ hrf Dp r C hr.le hε0) hwin _ hZ
    (multBound_chiD d hsd c ρ hρ hrf Dp r C hD hs hC hGT hgeo hdata hpde htime hε0 hε1)

/-- (c) `AOSplitZ d` at `thetaChi` with `L = 2√2/m`. -/
theorem aoSplitZ_chiD (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (hW : WindowChi d) (hZ : ZeroNChi d) : KWEnergyStepC3WDNorm265.AOSplitZ d := by
  intro D hD
  obtain ⟨hrf, c, ρ, hρ, rfl⟩ := hD
  obtain ⟨Dp, r, C, hr, hDp, hs, hC, hGT, hgeo, hdata, hpde, htime, hε0, hε1, hwin⟩ := hW c ρ hρ hrf
  exact ⟨r, thetaChi d c ρ hρ hrf, 2 * Real.sqrt 2 / margin d c ρ, kappa d c ρ Dp r C, MChi d c ρ hρ hrf,
    KWHTheta407.hTheta_chiD d c ρ hρ hrf r hr, kappa_nonneg d c ρ hρ hrf Dp r C hr.le hε0, hwin,
    hZ c ρ hρ hrf r,
    multBound_chiD d hsd c ρ hρ hrf Dp r C hDp hs hC hGT hgeo hdata hpde htime hε0 hε1⟩

/-- (c) consumer export: `AOTyped d` (245 binder) via 265 `AOTyped_of_Z` (H-loc is 253 `HLoc_of_open` inside). -/
theorem aoTyped_chiD (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (hW : WindowChi d) (hZ : ZeroNChi d) : KWEnergyStepC3S11Lean245.AOTyped d :=
  KWEnergyStepC3WDNorm265.AOTyped_of_Z d (aoSplitZ_chiD d hsd hW hZ)

/-- (C1) the `2√5 c ≤ 1` clause is load-bearing: `c := 1` fails for every `d D dD θ` (both H-AO forms). -/
theorem c1_HAOn_one_fails (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (θ : SpatialPoint → ℝ) : ¬ KWEnergyStepC3WDNorm265.HAOn d D dD θ 1 := by
  intro h
  have h5 : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have := h.2.1
  linarith

theorem c1_HAO_one_fails (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (θ : SpatialPoint → ℝ) : ¬ KWEnergyStepC3AOTyped253.HAO d D dD θ 1 := by
  intro h
  have h5 : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have := h.2.1
  linarith

end KWHAO415
