import R3Grad360

/-!
# Job 378: `RootMargin d D m` from 354's written margin under `diskD1 d D`, and the `MultBound (Mθ)` export

`diskD1 d D` (S11Star245.lean:36-38) gives `D = {x | (x.1-c.1)^2 + (x.2-c.2)^2 < ρ^2}` with `0 < ρ` and both roots
`(±a,0)` outside `closure D`.  354's margin is `m := min_± |c - (±a,0)| - ρ`.
(a) `RootMargin d D m` (triangle inequality) and `0 < m` (a root at distance `≤ ρ` from `c` lies in the closure).
(c) `KWR3Grad360.multBound_of_intGrad_margin` at this `m`; `ThetaBranch`, `GBound` (Atoms348.lean:42-49) stay named
binders (the 295/323 objects `θ_D`, `gθ_D` are written only).  `ScalarData d` is carried as a construction-only
binder (guard inert: the proof does not use it).
No `maxHeartbeats` option.
-/

set_option autoImplicit false

noncomputable section

namespace KWMargin378

open KWA3StaticSlices KWHEntAtoms348 KWH081L357 KWR3Grad360

/-- The `diskD1` planar disk (S11Star245.lean:38), named. -/
def disk (c : ℝ × ℝ) (ρ : ℝ) : Set (ℝ × ℝ) :=
  setOf (fun x : ℝ × ℝ => (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < ρ ^ 2)

/-- 354's written margin `m := min_± |c - (±a,0)| - ρ`. -/
noncomputable def margin (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) : ℝ :=
  min ‖KWComplexRootPotential.factor (d.a, 0) c.1 c.2‖ ‖KWComplexRootPotential.factor (-d.a, 0) c.1 c.2‖ - ρ

theorem factor_split (r c : ℝ × ℝ) (x w : ℝ) :
    KWComplexRootPotential.factor r x w =
      KWComplexRootPotential.factor r c.1 c.2 + KWComplexRootPotential.factor c x w := by
  simp only [KWComplexRootPotential.factor]; push_cast; ring

theorem norm_factor_sq (c : ℝ × ℝ) (x w : ℝ) :
    ‖KWComplexRootPotential.factor c x w‖ ^ 2 = (x - c.1) ^ 2 + (w - c.2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [KWComplexRootPotential.factor, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

theorem norm_factor_lt (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ) (x : ℝ × ℝ) (hx : x ∈ disk c ρ) :
    ‖KWComplexRootPotential.factor c x.1 x.2‖ < ρ := by
  have h2 := norm_factor_sq c x.1 x.2
  have hx' : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < ρ ^ 2 := hx
  have h0 := norm_nonneg (KWComplexRootPotential.factor c x.1 x.2)
  by_contra h
  push_neg at h
  nlinarith [mul_le_mul h h hρ.le h0]

/-- **(a), bound**: every point of the disk is at distance `≥ margin` from each root. -/
theorem rootMargin_of_disk (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    RootMargin d (disk c ρ) (margin d c ρ) := by
  intro x hx r hr
  have hlt := norm_factor_lt c ρ hρ x hx
  have e : KWComplexRootPotential.factor r x.1 x.2 - KWComplexRootPotential.factor c x.1 x.2 =
      KWComplexRootPotential.factor r c.1 c.2 := by
    rw [factor_split r c x.1 x.2]; ring
  have ht := norm_sub_le (KWComplexRootPotential.factor r x.1 x.2) (KWComplexRootPotential.factor c x.1 x.2)
  rw [e] at ht
  have hmin : min ‖KWComplexRootPotential.factor (d.a, 0) c.1 c.2‖
      ‖KWComplexRootPotential.factor (-d.a, 0) c.1 c.2‖ ≤ ‖KWComplexRootPotential.factor r c.1 c.2‖ := by
    simp only [KWTargetApproximation.roots, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  unfold margin
  linarith

/-- A point at Euclidean distance `≤ ρ` from `c` lies in the closure of the open disk. -/
theorem mem_closure_disk (c r : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (h : (r.1 - c.1) ^ 2 + (r.2 - c.2) ^ 2 ≤ ρ ^ 2) : r ∈ closure (disk c ρ) := by
  let g : ℝ → ℝ × ℝ := fun u => (c.1 + (1 - u) * (r.1 - c.1), c.2 + (1 - u) * (r.2 - c.2))
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 = r := by simp [g]
  have ht : Filter.Tendsto (fun n : ℕ => g (1 / ((n : ℝ) + 1))) Filter.atTop (nhds r) := by
    rw [← hg0]; exact (hg.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  refine mem_closure_of_tendsto ht (Filter.Eventually.of_forall fun n => ?_)
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  show (c.1 + (1 - 1 / ((n : ℝ) + 1)) * (r.1 - c.1) - c.1) ^ 2
      + (c.2 + (1 - 1 / ((n : ℝ) + 1)) * (r.2 - c.2) - c.2) ^ 2 < ρ ^ 2
  generalize 1 / ((n : ℝ) + 1) = u at hn hn1 ⊢
  have key : (c.1 + (1 - u) * (r.1 - c.1) - c.1) ^ 2 + (c.2 + (1 - u) * (r.2 - c.2) - c.2) ^ 2 =
      (1 - u) ^ 2 * ((r.1 - c.1) ^ 2 + (r.2 - c.2) ^ 2) := by ring
  rw [key]
  have ht1 : (1 - u) ^ 2 < 1 := by nlinarith
  have hA : (1 - u) ^ 2 * ((r.1 - c.1) ^ 2 + (r.2 - c.2) ^ 2) ≤ (1 - u) ^ 2 * ρ ^ 2 :=
    mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hB : (1 - u) ^ 2 * ρ ^ 2 < ρ ^ 2 := mul_lt_of_lt_one_left (pow_pos hρ 2) ht1
  linarith

theorem lt_norm_factor_of_not_mem (c r : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hr : r ∉ closure (disk c ρ)) :
    ρ < ‖KWComplexRootPotential.factor r c.1 c.2‖ := by
  by_contra h
  push_neg at h
  apply hr
  apply mem_closure_disk c r ρ hρ
  have h2 := norm_factor_sq r c.1 c.2
  have h0 := norm_nonneg (KWComplexRootPotential.factor r c.1 c.2)
  nlinarith [mul_le_mul h h h0 hρ.le]

/-- **(a), positivity**: `0 < margin` from `rootFree` of the disk (both roots outside its closure). -/
theorem margin_pos (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) : 0 < margin d c ρ := by
  have h0 := hrf.2 0
  have h1 := hrf.2 1
  have e0 : KWTargetApproximation.center d 0 = d.a := by simp [KWTargetApproximation.center]
  have e1 : KWTargetApproximation.center d 1 = -d.a := by simp [KWTargetApproximation.center]
  rw [e0] at h0
  rw [e1] at h1
  unfold margin
  exact sub_pos.2 (lt_min (lt_norm_factor_of_not_mem c _ ρ hρ h0) (lt_norm_factor_of_not_mem c _ ρ hρ h1))

/-- **(a)**: under `ScalarData d` (construction-only, inert) and `diskD1 d D`, 354's margin of the disk's
center/radius is a positive `RootMargin` constant for `D`. -/
theorem rootMargin_354 (d : KWTargetApproximation.Data) (_hsd : KWMinimumTarget.ScalarData d)
    (D : Set (ℝ × ℝ)) (hD : KWEnergyStepC3S11Lean245.diskD1 d D) :
    ∃ (c : ℝ × ℝ) (ρ : ℝ), 0 < ρ ∧ D = disk c ρ ∧ 0 < margin d c ρ ∧ RootMargin d D (margin d c ρ) := by
  obtain ⟨hrf, c, ρ, hρ, rfl⟩ := hD
  exact ⟨c, ρ, hρ, rfl, margin_pos d c ρ hρ hrf, rootMargin_of_disk d c ρ hρ⟩

/-- **(c)** at an explicit disk: `MultBound (Mθ)` with `G := 2/margin`; left: `hD`, `hs`, `EtaFinite`, `IntGrad081`,
the `ε` binders, `0 ≤ L`, and the named (b) residuals `ThetaBranch`, `GBound`. -/
theorem multBound_of_disk (d : KWTargetApproximation.Data) (_hsd : KWMinimumTarget.ScalarData d)
    (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ))
    (Dp : Set (ℝ × ℝ)) (r : ℝ) (θ : SpatialPoint → ℝ) (g : SpatialPoint → Fin 4 → ℝ) (C L : ℝ)
    (hD : disk c ρ ⊆ Dp)
    (hs : ∀ z ∈ strip (disk c ρ) r, DifferentiableAt ℝ d.scalar (z 0, z 1, z 2)) (hfin : EtaFinite d Dp r)
    (hig : IntGrad081 d (disk c ρ) Dp C r)
    (hε0 : 0 ≤ (1 + C) * eta d Dp (5 * r / 4)) (hε1 : (1 + C) * eta d Dp (5 * r / 4) ≤ 1)
    (hL0 : 0 ≤ L) (hθ : ThetaBranch d (disk c ρ) r θ) (hgL : GBound (disk c ρ) r g L) :
    KWEnergyStepC3WDNorm265.MultBound (disk c ρ) r
      (24 * (2 * ((1 + C) * eta d Dp (5 * r / 4)) + (2 / margin d c ρ + L) * r)) (KWMTheta307.Mth d θ g) :=
  multBound_of_intGrad_margin d (disk c ρ) Dp r θ g C L (margin d c ρ) hD (margin_pos d c ρ hρ hrf)
    (rootMargin_of_disk d c ρ hρ) hs hfin hig hε0 hε1 hL0 hθ hgL

/-- **(c)** from `diskD1 d D`: the disk data is recovered and the export holds with `m := margin d c ρ`. -/
theorem multBound_of_diskD1 (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (D : Set (ℝ × ℝ)) (hdisk : KWEnergyStepC3S11Lean245.diskD1 d D) :
    ∃ (c : ℝ × ℝ) (ρ : ℝ), D = disk c ρ ∧ 0 < margin d c ρ ∧
      ∀ (Dp : Set (ℝ × ℝ)) (r : ℝ) (θ : SpatialPoint → ℝ) (g : SpatialPoint → Fin 4 → ℝ) (C L : ℝ),
        D ⊆ Dp → (∀ z ∈ strip D r, DifferentiableAt ℝ d.scalar (z 0, z 1, z 2)) → EtaFinite d Dp r →
        IntGrad081 d D Dp C r → 0 ≤ (1 + C) * eta d Dp (5 * r / 4) → (1 + C) * eta d Dp (5 * r / 4) ≤ 1 →
        0 ≤ L → ThetaBranch d D r θ → GBound D r g L →
        KWEnergyStepC3WDNorm265.MultBound D r
          (24 * (2 * ((1 + C) * eta d Dp (5 * r / 4)) + (2 / margin d c ρ + L) * r)) (KWMTheta307.Mth d θ g) := by
  obtain ⟨hrf, c, ρ, hρ, rfl⟩ := hdisk
  exact ⟨c, ρ, rfl, margin_pos d c ρ hρ hrf, fun Dp r θ g C L hD hs hfin hig hε0 hε1 hL0 hθ hgL =>
    multBound_of_disk d hsd c ρ hρ hrf Dp r θ g C L hD hs hfin hig hε0 hε1 hL0 hθ hgL⟩

end KWMargin378
