import Grad398
import Join398

/-!
# Job 407 (a): review-398 seam lemmas re-homed off `Witness378` (R-398-SEAM)

Verbatim copies of `KWReview398R.{gSlot, gSlot_thetaD, sCD_congr, transfer, disk_open, disk_sub, cutoff_rows}` and
`KWReview398R2.multBound_cutoff_diskD1` (review 398 src/Review398R.lean, src/Review398R2.lean), without the
`rc_*` controls, in a module importing only `Grad398`/`Join398`.  Namespace `KWSeam407`.
-/

set_option autoImplicit false

noncomputable section

namespace KWSeam407

open KWA3StaticSlices KWHEntAtoms348 KWH081L357 KWHGradGT313 KWIntGrad377 KWR3Grad360 KWMargin378
  KWTheta398 KWGrad398

/-- 323's slot `(0, spatialCoordDeriv theta')` at an arbitrary `theta'` (same shape as `KWGrad398.gD`). -/
def gSlot (θ' : SpatialPoint → ℝ) : SpatialPoint → Fin 4 → ℝ :=
  fun z => Fin.cases (motive := fun _ => ℝ) 0 (fun j : Fin 3 => spatialCoordDeriv θ' z j)

theorem gSlot_thetaD (d : KWTargetApproximation.Data) (c : ℝ × ℝ) : gSlot (thetaD d c) = gD d c := rfl

/-- Derivative locality: `spatialCoordDeriv` only sees `theta` near the base point. -/
theorem sCD_congr (θ' θ : SpatialPoint → ℝ) (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hθ : ∀ z : SpatialPoint, (z 0, z 1) ∈ U → θ' z = θ z) (z : SpatialPoint) (hz : (z 0, z 1) ∈ U)
    (j : Fin 3) : spatialCoordDeriv θ' z j = spatialCoordDeriv θ z j := by
  unfold spatialCoordDeriv
  apply Filter.EventuallyEq.deriv_eq
  have hc : Continuous fun s : ℝ => (Function.update z j s 0, Function.update z j s 1) := by
    first
      | exact ((continuous_apply 0).comp (continuous_const.update j continuous_id)).prodMk
          ((continuous_apply 1).comp (continuous_const.update j continuous_id))
      | fun_prop
  have h0 : (fun s : ℝ => (Function.update z j s 0, Function.update z j s 1)) (z j) = (z 0, z 1) := by
    simp only [Function.update_eq_self]
  have hmem : (fun s : ℝ => (Function.update z j s 0, Function.update z j s 1)) ⁻¹' U ∈ nhds (z j) :=
    hc.continuousAt.preimage_mem_nhds (by simp only [Function.update_eq_self]; exact hU.mem_nhds hz)
  filter_upwards [hmem] with s hs
  exact hθ _ hs

/-- Generic transfer: any `theta'` equal to `thetaD d c` over an open `U ⊇ disk c rho` satisfies both (b) rows. -/
theorem transfer (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hDU : disk c ρ ⊆ U) (θ' : SpatialPoint → ℝ)
    (hθ : ∀ z : SpatialPoint, (z 0, z 1) ∈ U → θ' z = thetaD d c z) (r : ℝ) :
    ThetaBranch d (disk c ρ) r θ' ∧ GBound (disk c ρ) r (gSlot θ') (2 * Real.sqrt 2 / margin d c ρ) := by
  have hm := margin_pos d c ρ hρ hrf
  obtain ⟨h1, h2⟩ := factor_ne_of_margin d c ρ hρ hm
  have hg := gBound_disk d c ρ hρ hrf r
  refine ⟨fun z hz => ?_, fun z hz l => ?_⟩
  · rw [hθ z (hDU hz.1)]; exact branch_at d c z h1 h2
  · have hzU : (z 0, z 1) ∈ U := hDU hz.1
    have key : gSlot θ' z l = gD d c z l := by
      refine Fin.cases ?_ (fun j => ?_) l
      · rfl
      · show spatialCoordDeriv θ' z j = spatialCoordDeriv (thetaD d c) z j
        exact sCD_congr θ' (thetaD d c) U hU hθ z hzU j
    rw [key]; exact hg z hz l

theorem disk_open (c : ℝ × ℝ) (R : ℝ) : IsOpen (disk c R) :=
  isOpen_lt (by fun_prop) continuous_const

theorem disk_sub (c : ℝ × ℝ) (ρ m : ℝ) (hρ : 0 < ρ) (hm : 0 < m) : disk c ρ ⊆ disk c (ρ + m / 4) := by
  intro x hx
  have hx' : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < ρ ^ 2 := hx
  show (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < (ρ + m / 4) ^ 2
  nlinarith

/-- (b) at 295's `theta_D = chi * phi_D` on every `diskD1` disk, for EVERY cutoff `chi` with `chi = 1` on
`B(c, rho + m/4)`; the slot is 323's `gtheta` at that object. -/
theorem cutoff_rows (d : KWTargetApproximation.Data) (_hsd : KWMinimumTarget.ScalarData d)
    (D : Set (ℝ × ℝ)) (hD : KWEnergyStepC3S11Lean245.diskD1 d D) :
    ∃ (c : ℝ × ℝ) (ρ : ℝ), 0 < ρ ∧ D = disk c ρ ∧ 0 < margin d c ρ ∧
      ∀ χ : ℝ × ℝ → ℝ, (∀ x ∈ disk c (ρ + margin d c ρ / 4), χ x = 1) → ∀ r : ℝ,
        ThetaBranch d D r (fun z => χ (z 0, z 1) * thetaD d c z) ∧
        GBound D r (gSlot (fun z => χ (z 0, z 1) * thetaD d c z)) (2 * Real.sqrt 2 / margin d c ρ) := by
  obtain ⟨hrf, c, ρ, hρ, rfl⟩ := hD
  have hm := margin_pos d c ρ hρ hrf
  refine ⟨c, ρ, hρ, rfl, hm, fun χ hχ r => ?_⟩
  exact transfer d c ρ hρ hrf _ (disk_open c _) (disk_sub c ρ _ hρ hm) _
    (fun z hz => by rw [hχ _ hz, one_mul]) r

theorem multBound_cutoff_diskD1 (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (D : Set (ℝ × ℝ)) (hdisk : KWEnergyStepC3S11Lean245.diskD1 d D) :
    ∃ (c : ℝ × ℝ) (ρ : ℝ), 0 < ρ ∧ D = disk c ρ ∧ 0 < margin d c ρ ∧
      ∀ χ : ℝ × ℝ → ℝ, (∀ x ∈ disk c (ρ + margin d c ρ / 4), χ x = 1) →
      ∀ (Dp : Set (ℝ × ℝ)) (r C : ℝ), D ⊆ Dp →
        (∀ z ∈ strip D r, DifferentiableAt ℝ d.scalar (z 0, z 1, z 2)) → CT ≤ C → GT231 →
        RGeo d D Dp r → RData d Dp → RPde d Dp → RTime d →
        0 ≤ (1 + C) * eta d Dp (5 * r / 4) → (1 + C) * eta d Dp (5 * r / 4) ≤ 1 →
        KWEnergyStepC3WDNorm265.MultBound D r
          (24 * (2 * ((1 + C) * eta d Dp (5 * r / 4)) +
            (2 / margin d c ρ + 2 * Real.sqrt 2 / margin d c ρ) * r))
          (KWMTheta307.Mth d (fun z => χ (z 0, z 1) * thetaD d c z)
            (gSlot (fun z => χ (z 0, z 1) * thetaD d c z))) := by
  obtain ⟨hrf, c, ρ, hρ, rfl⟩ := hdisk
  have hm := margin_pos d c ρ hρ hrf
  refine ⟨c, ρ, hρ, rfl, hm, fun χ hχ Dp r C hD hs hC hGT hgeo hdata hpde htime hε0 hε1 => ?_⟩
  obtain ⟨hTB, hGB⟩ := transfer d c ρ hρ hrf _ (disk_open c _) (disk_sub c ρ _ hρ hm)
    (fun z => χ (z 0, z 1) * thetaD d c z) (fun z hz => by show χ (z 0, z 1) * thetaD d c z = thetaD d c z; rw [hχ _ hz, one_mul]) r
  exact multBound_of_disk d hsd c ρ hρ hrf Dp r _ _ C (2 * Real.sqrt 2 / margin d c ρ) hD hs
    hgeo.1 (intGrad081_of_gt231_eps d (disk c ρ) Dp C r hC hGT hgeo hdata hpde htime hε1) hε0 hε1
    (div_nonneg (by positivity) hm.le) hTB hGB

end KWSeam407
