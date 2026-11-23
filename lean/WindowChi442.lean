import ZeroNChi427

/-!
# Job 442 (ENERGY-STEPC3-WINDOWCHI-Lean): `WindowChi d` along the 428 choice of `Dp, r, C`

428 choice (REVIEW 428:19-58): `C := CT`, `Dp := disk c (ρ + m/2)` with `m := margin d c ρ`,
`r := min (4 y★/5) rGeo`.  Proved here in Lean: B1, B2, B3 (from `ScalarSmooth`), B4, B6 (`EtaFinite` and the
`3r/8` clause), B10, B11 (the `sSup` step, `Real.sSup_le`), B12 (the window `2√5 κ ≤ 1`).
Named (not proved): `GT231` (B5, literature import, never proved here); the S3 → y★ step `YStarChi d`;
`RData`, `RPde` (the D4 laplacian bridge) at the chosen `Dp` (`DataChi d`).  B9 `RTime` is proved (`rfl`).
No `maxHeartbeats` option anywhere.
-/

set_option autoImplicit false

noncomputable section

namespace KWWindowChi442

open KWA3StaticSlices KWMargin378 KWHAO415 KWIntGrad377 KWH081L357 KWHGradGT313

/-- 428 `c★/(4(1+CT))` in the `(1+C) η ≤ 1/(192√5)` normalization (`c★ = 1/(48√5)`). -/
noncomputable def tau : ℝ := 1 / (192 * Real.sqrt 5 * (1 + CT))

/-- 428 geometric height `r_geo`, normalized so that `(2+2√2) r/m ≤ c★/2`. -/
noncomputable def rGeo (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) : ℝ :=
  margin d c ρ / (96 * Real.sqrt 5 * (2 + 2 * Real.sqrt 2))

/-- 428 outer disk. -/
noncomputable def Dp (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) : Set (ℝ × ℝ) :=
  disk c (ρ + margin d c ρ / 2)

/-- Named: the S3 → y★ step (428 B6 source): on each root-free disk, `|h0| ≤ τ` below a positive height over `Dp`. -/
noncomputable def YStarChi (d : KWTargetApproximation.Data) : Prop :=
  ∀ (c : ℝ × ℝ) (ρ : ℝ), 0 < ρ → KWEnergyStepC3S11Lean245.rootFree d (disk c ρ) →
    ∃ ys : ℝ, 0 < ys ∧ ∀ z : SpatialPoint, (z 0, z 1) ∈ Dp d c ρ → 0 < z 2 → z 2 < ys →
      |KWHEntAtoms348.h0 d z| ≤ tau

/-- Named: the data rows 428 B7 (`RData`) and B8 (`RPde`, the D4 laplacian bridge) at `Dp`. -/
noncomputable def DataChi (d : KWTargetApproximation.Data) : Prop :=
  ∀ (c : ℝ × ℝ) (ρ : ℝ), 0 < ρ → KWEnergyStepC3S11Lean245.rootFree d (disk c ρ) →
    RData d (Dp d c ρ) ∧ RPde d (Dp d c ρ)

/-- B9 `RTime d` for every `d`: `h0F` reads only `q 1, q 2, q 3` (definitional). -/
theorem rTime (d : KWTargetApproximation.Data) : RTime d := by
  intro q; rfl

theorem tau_pos : 0 < tau := by
  unfold tau CT; positivity

/-- B12 arithmetic: the window from the two half-budgets (C1 guard is the conclusion). -/
theorem window_of_bounds (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (D : Set (ℝ × ℝ)) (r C : ℝ)
    (hm : 0 < margin d c ρ) (hr : 0 ≤ r) (he : 192 * Real.sqrt 5 * ((1 + C) * eta d D (5 * r / 4)) ≤ 1)
    (hrg : 96 * Real.sqrt 5 * ((2 + 2 * Real.sqrt 2) * r) ≤ margin d c ρ) :
    2 * Real.sqrt 5 * kappa d c ρ D r C ≤ 1 := by
  unfold kappa
  set m := margin d c ρ with hmdef
  set e := (1 + C) * eta d D (5 * r / 4)
  have hX : (2 / m + 2 * Real.sqrt 2 / m) * r = (2 + 2 * Real.sqrt 2) * r / m := by
    field_simp
  rw [hX]
  have h2 : 48 * Real.sqrt 5 * ((2 + 2 * Real.sqrt 2) * r / m) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hm]
    linarith
  nlinarith

/-- B11 via `Real.sSup_le` and B6(a) via the same pointwise bound. -/
theorem eta_le_of_bound (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (s : ℝ)
    (hb : ∀ z ∈ strip D s, |KWHEntAtoms348.h0 d z| ≤ tau) :
    eta d D s ≤ tau ∧ BddAbove ((fun z => |KWHEntAtoms348.h0 d z|) '' strip D s) := by
  refine ⟨?_, ?_⟩
  · unfold eta
    apply Real.sSup_le _ tau_pos.le
    rintro _ ⟨z, hz, rfl⟩
    exact hb z hz
  · exact ⟨tau, by rintro _ ⟨z, hz, rfl⟩; exact hb z hz⟩

/-- B6 geometric clause: a `3r/8`-neighbourhood of `disk c ρ` lies in `disk c (ρ + m/2)` when `3r/8 ≤ m/2`. -/
theorem geo_clause (c : ℝ × ℝ) (ρ m s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hsm : s ≤ m / 2) :
    ∀ w ∈ disk c ρ, ∀ x : ℝ × ℝ, (x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2 < s ^ 2 → x ∈ disk c (ρ + m / 2) := by
  intro w hw x hx
  simp only [disk, Set.mem_setOf_eq] at hw ⊢
  set u1 := w.1 - c.1
  set u2 := w.2 - c.2
  set v1 := x.1 - w.1
  set v2 := x.2 - w.2
  have e1 : x.1 - c.1 = u1 + v1 := by simp [u1, v1]
  have e2 : x.2 - c.2 = u2 + v2 := by simp [u2, v2]
  rw [e1, e2]
  have h1 : s ^ 2 * (u1 ^ 2 + u2 ^ 2) < s ^ 2 * ρ ^ 2 := by
    have : 0 < s ^ 2 := by positivity
    exact mul_lt_mul_of_pos_left hw this
  have h2 : ρ ^ 2 * (v1 ^ 2 + v2 ^ 2) < ρ ^ 2 * s ^ 2 := by
    have : 0 < ρ ^ 2 := by positivity
    exact mul_lt_mul_of_pos_left hx this
  have huv : 2 * (ρ * s) * (u1 * v1 + u2 * v2) < 2 * (ρ * s) * (ρ * s) := by
    nlinarith [sq_nonneg (s * u1 - ρ * v1), sq_nonneg (s * u2 - ρ * v2)]
  have hps : 0 < ρ * s := mul_pos hρ hs
  have hdot : u1 * v1 + u2 * v2 < ρ * s := by
    by_contra hcon
    push_neg at hcon
    nlinarith
  have h3 : (u1 + v1) ^ 2 + (u2 + v2) ^ 2 < (ρ + s) ^ 2 := by nlinarith [hw, hx, hdot]
  have h4 : (ρ + s) ^ 2 ≤ (ρ + m / 2) ^ 2 := by nlinarith
  exact lt_of_lt_of_le h3 h4

/-- B3 from `ScalarSmooth`: `d.scalar` is differentiable on every strip. -/
theorem hs_of_smooth (d : KWTargetApproximation.Data) (hsm : KWMinimumTarget.ScalarSmooth d)
    (D : Set (ℝ × ℝ)) (r : ℝ) :
    ∀ z ∈ strip D r, DifferentiableAt ℝ d.scalar (z 0, z 1, z 2) := by
  intro z hz
  have hopen : IsOpen KWMinimumTarget.scalarHalfSpace :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  have hmem : (z 0, z 1, z 2) ∈ KWMinimumTarget.scalarHalfSpace := hz.2.1
  exact ((hsm.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp))

/-- (c) `WindowChi d` from `ScalarData d`, `GT231` and the named `YStarChi d`, `DataChi d`. -/
theorem windowChi_of (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (hGT : GT231) (hY : YStarChi d) (hD : DataChi d) : WindowChi d := by
  intro c ρ hρ hrf
  have hm : 0 < margin d c ρ := margin_pos d c ρ hρ hrf
  obtain ⟨ys, hys, hb⟩ := hY c ρ hρ hrf
  obtain ⟨hRD, hRP⟩ := hD c ρ hρ hrf
  set m := margin d c ρ with hmdef
  have hK : 0 < 96 * Real.sqrt 5 * (2 + 2 * Real.sqrt 2) := by positivity
  have hrG : 0 < rGeo d c ρ := div_pos hm hK
  set r := min (4 * ys / 5) (rGeo d c ρ) with hrdef
  have hr : 0 < r := lt_min (by positivity) hrG
  have hr1 : r ≤ 4 * ys / 5 := min_le_left _ _
  have hr2 : r ≤ rGeo d c ρ := min_le_right _ _
  -- the pointwise bound on the strip over `Dp` at height `5r/4 ≤ ys`
  have hbnd : ∀ z ∈ strip (Dp d c ρ) (5 * r / 4), |KWHEntAtoms348.h0 d z| ≤ tau := by
    intro z hz
    exact hb z hz.1 hz.2.1 (by linarith [hz.2.2])
  obtain ⟨heta, hfin⟩ := eta_le_of_bound d (Dp d c ρ) (5 * r / 4) hbnd
  have heta0 : 0 ≤ eta d (Dp d c ρ) (5 * r / 4) := by
    unfold eta; apply Real.sSup_nonneg; rintro _ ⟨z, _, rfl⟩; exact abs_nonneg _
  have hCT : 0 < 1 + CT := by unfold CT; positivity
  have h5 : 0 < Real.sqrt 5 := by positivity
  have hmain : 192 * Real.sqrt 5 * ((1 + CT) * eta d (Dp d c ρ) (5 * r / 4)) ≤ 1 := by
    have : (1 + CT) * eta d (Dp d c ρ) (5 * r / 4) ≤ (1 + CT) * tau :=
      mul_le_mul_of_nonneg_left heta hCT.le
    have ht : 192 * Real.sqrt 5 * ((1 + CT) * tau) = 1 := by
      unfold tau; field_simp
    have hpos : 0 ≤ 192 * Real.sqrt 5 := by positivity
    calc 192 * Real.sqrt 5 * ((1 + CT) * eta d (Dp d c ρ) (5 * r / 4))
        ≤ 192 * Real.sqrt 5 * ((1 + CT) * tau) := mul_le_mul_of_nonneg_left this hpos
      _ = 1 := ht
  have hrg : 96 * Real.sqrt 5 * ((2 + 2 * Real.sqrt 2) * r) ≤ m := by
    have : 96 * Real.sqrt 5 * ((2 + 2 * Real.sqrt 2) * rGeo d c ρ) = m := by
      unfold rGeo; rw [← hmdef]; field_simp; ring
    rw [← this]
    have hp : 0 ≤ 96 * Real.sqrt 5 * (2 + 2 * Real.sqrt 2) := hK.le
    nlinarith
  have hrm : r ≤ m := by
    have h1 : 1 ≤ 96 * Real.sqrt 5 * (2 + 2 * Real.sqrt 2) := by
      have : 1 ≤ Real.sqrt 5 := by rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have : rGeo d c ρ ≤ m := by
      unfold rGeo; rw [div_le_iff₀ hK]; nlinarith
    linarith
  refine ⟨Dp d c ρ, r, CT, hr, ?_, hs_of_smooth d hsd.1 _ r, le_rfl, hGT, ⟨hfin, ?_⟩, hRD, hRP, rTime d,
    mul_nonneg hCT.le heta0, ?_, window_of_bounds d c ρ _ r CT hm hr.le hmain hrg⟩
  · intro x hx
    simp only [Dp, disk, Set.mem_setOf_eq, ← hmdef] at hx ⊢
    nlinarith [hm, hρ]
  · exact geo_clause c ρ m (3 * r / 8) hρ (by positivity) (by linarith)
  · have : (1 + CT) * eta d (Dp d c ρ) (5 * r / 4) ≤ 1 / (192 * Real.sqrt 5) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h1 : 1 / (192 * Real.sqrt 5) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
    linarith

/-- (d) export: `AOTyped d` via 427 with `ScalarData d`, `GT231`, `YStarChi d`, `DataChi d` named (four binders). -/
theorem aoTyped_of_gt231_yStar_data (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (hGT : GT231) (hY : YStarChi d) (hD : DataChi d) : KWEnergyStepC3S11Lean245.AOTyped d :=
  KWZeroNChi427.aoTyped_of_windowChi d hsd (windowChi_of d hsd hGT hY hD)

end KWWindowChi442
