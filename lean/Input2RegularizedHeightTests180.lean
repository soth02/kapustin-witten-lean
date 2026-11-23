import Input2HeightCutoffProfile165
set_option autoImplicit false
open MeasureTheory Filter Set KWSeamm280
open scoped Topology ContDiff ENNReal
namespace Input2RegularizedHeightTests180

/-! Helpers for the upper cutoff `zeta` and the lower-cutoff regularized test family `phi_delta`. -/

noncomputable def b0_profile (t : ℝ) : ℝ :=
  Real.smoothTransition (t - 1)

noncomputable def zeta_cutoff (h y : ℝ) : ℝ :=
  1 - Real.smoothTransition (3 * y / h - 1)

noncomputable def delta_seq (h : ℝ) (n : ℕ) : ℝ :=
  h / (12 * ((n : ℝ) + 1))

noncomputable def phi_delta (h delta e y : ℝ) : ℝ :=
  Real.smoothTransition (y / delta - 1) *
    (1 - Real.smoothTransition (3 * y / h - 1)) *
    (y / (y + e))

theorem zeta_contDiff (h : ℝ) : ContDiff ℝ ∞ (zeta_cutoff h) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => 3 * y / h) :=
    (contDiff_const.mul contDiff_id).div_const h
  exact contDiff_const.sub (Input2HeightCutoffProfile165.profile_contDiff.comp h1)

theorem zeta_differentiable (h : ℝ) : Differentiable ℝ (zeta_cutoff h) :=
  (zeta_contDiff h).differentiable (mod_cast le_top)

theorem zeta_bounds (h y : ℝ) : 0 ≤ zeta_cutoff h y ∧ zeta_cutoff h y ≤ 1 := by
  dsimp [zeta_cutoff]
  have h0 := Real.smoothTransition.nonneg (3 * y / h - 1)
  have h1 := Real.smoothTransition.le_one (3 * y / h - 1)
  exact ⟨by linarith, by linarith⟩

theorem zeta_eq_one_of_le {h y : ℝ} (hh : 0 < h) (hy : y ≤ h / 3) :
    zeta_cutoff h y = 1 := by
  dsimp [zeta_cutoff]
  have h1 : 3 * y / h ≤ 1 := (div_le_one hh).mpr (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem zeta_eq_zero_of_le {h y : ℝ} (hh : 0 < h) (hy : 2 * h / 3 ≤ y) :
    zeta_cutoff h y = 0 := by
  dsimp [zeta_cutoff]
  have h2 : 2 ≤ 3 * y / h := (le_div_iff₀ hh).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem zeta_hasDerivAt (h y : ℝ) :
    HasDerivAt (zeta_cutoff h) (-(deriv b0_profile (3 * y / h) * (3 * 1 / h))) y := by
  have hb : HasDerivAt b0_profile (deriv b0_profile (3 * y / h)) (3 * y / h) :=
    (Input2HeightCutoffProfile165.profile_differentiable (3 * y / h)).hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ => 3 * s / h) (3 * 1 / h) y :=
    ((hasDerivAt_id y).const_mul 3).div_const h
  have hcomp : HasDerivAt (b0_profile ∘ fun s : ℝ => 3 * s / h)
      (deriv b0_profile (3 * y / h) * (3 * 1 / h)) y :=
    hb.comp y hlin
  exact hcomp.const_sub 1

theorem zeta_deriv_bound {h D : ℝ} (hh : 0 < h)
    (hD : ∀ t : ℝ, |deriv b0_profile t| ≤ D) (y : ℝ) :
    |deriv (zeta_cutoff h) y| ≤ 3 * D / h := by
  rw [(zeta_hasDerivAt h y).deriv, abs_neg, abs_mul]
  have hpos : 0 < (3 : ℝ) * 1 / h := by positivity
  rw [abs_of_pos hpos]
  calc |deriv b0_profile (3 * y / h)| * (3 * 1 / h)
      ≤ D * (3 * 1 / h) := mul_le_mul_of_nonneg_right (hD _) hpos.le
    _ = 3 * D / h := by ring

theorem phi_delta_eq_zero_of_le_delta {h delta e y : ℝ} (hdelta : 0 < delta) (hy : y ≤ delta) :
    phi_delta h delta e y = 0 := by
  dsimp [phi_delta]
  have h1 : y / delta ≤ 1 := (div_le_one hdelta).mpr hy
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem phi_delta_eq_zero_of_two_thirds_le {h delta e y : ℝ} (hh : 0 < h) (hy : 2 * h / 3 ≤ y) :
    phi_delta h delta e y = 0 := by
  have hz : zeta_cutoff h y = 0 := zeta_eq_zero_of_le hh hy
  dsimp [phi_delta, zeta_cutoff] at hz ⊢
  rw [hz]
  ring

theorem phi_delta_contDiff {h delta e : ℝ} (hdelta : 0 < delta) (he : 0 < e) :
    ContDiff ℝ ∞ (phi_delta h delta e) := by
  rw [contDiff_iff_contDiffAt]
  intro y₀
  by_cases hy0 : y₀ < delta
  · have hev : phi_delta h delta e =ᶠ[𝓝 y₀] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds hy0] with y hy
      exact phi_delta_eq_zero_of_le_delta hdelta hy.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hy_pos : 0 < y₀ := by linarith
    have hye : y₀ + e ≠ 0 := by linarith
    have hc1 : ContDiffAt ℝ ∞ (fun y : ℝ => Real.smoothTransition (y / delta - 1)) y₀ :=
      (Input2HeightCutoffProfile165.profile_contDiff.comp (contDiff_id.div_const delta)).contDiffAt
    have hc2 : ContDiffAt ℝ ∞ (zeta_cutoff h) y₀ := (zeta_contDiff h).contDiffAt
    have hc3 : ContDiffAt ℝ ∞ (fun y : ℝ => y / (y + e)) y₀ :=
      contDiffAt_id.div (contDiffAt_id.add contDiffAt_const) hye
    exact (hc1.mul hc2).mul hc3

theorem phi_delta_tsupport_subset_Icc {h delta e : ℝ} (hh : 0 < h) (hdelta : 0 < delta) :
    tsupport (phi_delta h delta e) ⊆ Icc delta (2 * h / 3) := by
  refine closure_minimal (fun y hy => ?_) isClosed_Icc
  rw [Function.mem_support] at hy
  refine ⟨?_, ?_⟩
  · by_contra hlt
    exact hy (phi_delta_eq_zero_of_le_delta hdelta (le_of_not_ge hlt))
  · by_contra hgt
    exact hy (phi_delta_eq_zero_of_two_thirds_le hh (le_of_not_ge hgt))

theorem phi_delta_hasCompactSupport {h delta e : ℝ} (hh : 0 < h) (hdelta : 0 < delta) :
    HasCompactSupport (phi_delta h delta e) :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
    (phi_delta_tsupport_subset_Icc hh hdelta)

theorem phi_delta_tsupport_subset_Ioo {h delta e : ℝ} (hh : 0 < h) (hdelta : 0 < delta) :
    tsupport (phi_delta h delta e) ⊆ Ioo 0 h := by
  intro y hy
  have hmem := phi_delta_tsupport_subset_Icc hh hdelta hy
  exact ⟨lt_of_lt_of_le hdelta hmem.1, lt_of_le_of_lt hmem.2 (by linarith)⟩

theorem phi_delta_bounds {h delta e : ℝ} (hdelta : 0 < delta) (he : 0 < e) (y : ℝ) :
    0 ≤ phi_delta h delta e y ∧ phi_delta h delta e y ≤ 1 := by
  by_cases hy : y ≤ 0
  · rw [phi_delta_eq_zero_of_le_delta hdelta (by linarith)]
    exact ⟨le_rfl, zero_le_one⟩
  · have hy_pos : 0 < y := not_le.mp hy
    have hye_pos : 0 < y + e := by linarith
    have hb0 : 0 ≤ Real.smoothTransition (y / delta - 1) :=
      Real.smoothTransition.nonneg _
    have hb1 : Real.smoothTransition (y / delta - 1) ≤ 1 :=
      Real.smoothTransition.le_one _
    obtain ⟨hz0, hz1⟩ := zeta_bounds h y
    have hr0 : 0 ≤ y / (y + e) := div_nonneg hy_pos.le hye_pos.le
    have hr1 : y / (y + e) ≤ 1 := (div_le_one hye_pos).mpr (by linarith)
    dsimp [phi_delta]
    refine ⟨mul_nonneg (mul_nonneg hb0 hz0) hr0, ?_⟩
    have hbz1 : Real.smoothTransition (y / delta - 1) *
        (1 - Real.smoothTransition (3 * y / h - 1)) ≤ 1 * 1 :=
      mul_le_mul hb1 hz1 hz0 zero_le_one
    calc Real.smoothTransition (y / delta - 1) *
          (1 - Real.smoothTransition (3 * y / h - 1)) * (y / (y + e))
        ≤ (1 * 1) * 1 := mul_le_mul hbz1 hr1 hr0 (by norm_num)
      _ = 1 := by ring

theorem phi_delta_div_eq {h delta e y : ℝ} (hy : 0 < y) :
    phi_delta h delta e y / y =
      Real.smoothTransition (y / delta - 1) * zeta_cutoff h y * (1 / (y + e)) := by
  dsimp [phi_delta, zeta_cutoff]
  have hy0 : y ≠ 0 := hy.ne'
  calc Real.smoothTransition (y / delta - 1) *
        (1 - Real.smoothTransition (3 * y / h - 1)) * (y / (y + e)) / y
      = Real.smoothTransition (y / delta - 1) *
          (1 - Real.smoothTransition (3 * y / h - 1)) * (1 / (y + e)) * (y / y) := by ring
    _ = Real.smoothTransition (y / delta - 1) *
          (1 - Real.smoothTransition (3 * y / h - 1)) * (1 / (y + e)) := by
        rw [div_self hy0, mul_one]

theorem one_div_add_le_one_div {y e : ℝ} (hy : 0 < y) (he : 0 < e) :
    1 / (y + e) ≤ 1 / e := by
  have hye : 0 < y + e := by linarith
  rw [div_le_iff₀ hye]
  have he1 : (1 / e) * e = 1 := one_div_mul_cancel he.ne'
  have he_pos : 0 < 1 / e := one_div_pos.mpr he
  nlinarith

theorem phi_delta_div_abs_le {h delta e y : ℝ} (he : 0 < e) (hy : 0 < y) :
    |phi_delta h delta e y / y| ≤ 1 / e := by
  rw [phi_delta_div_eq hy]
  have hye_pos : 0 < y + e := by linarith
  have hb0 : 0 ≤ Real.smoothTransition (y / delta - 1) := Real.smoothTransition.nonneg _
  have hb1 : Real.smoothTransition (y / delta - 1) ≤ 1 := Real.smoothTransition.le_one _
  obtain ⟨hz0, hz1⟩ := zeta_bounds h y
  have hr0 : 0 ≤ 1 / (y + e) := (one_div_pos.mpr hye_pos).le
  have hr1 : 1 / (y + e) ≤ 1 / e := one_div_add_le_one_div hy he
  have hnonneg : 0 ≤ Real.smoothTransition (y / delta - 1) * zeta_cutoff h y * (1 / (y + e)) :=
    mul_nonneg (mul_nonneg hb0 hz0) hr0
  rw [abs_of_nonneg hnonneg]
  have hbz1 : Real.smoothTransition (y / delta - 1) * zeta_cutoff h y ≤ 1 * 1 :=
    mul_le_mul hb1 hz1 hz0 zero_le_one
  calc Real.smoothTransition (y / delta - 1) * zeta_cutoff h y * (1 / (y + e))
      ≤ (1 * 1) * (1 / e) := mul_le_mul hbz1 hr1 hr0 (by norm_num)
    _ = 1 / e := by ring

theorem r_hasDerivAt {e y : ℝ} (he : 0 < e) (hy : 0 < y) :
    HasDerivAt (fun s : ℝ => s / (s + e)) (e / (y + e) ^ 2) y := by
  have hye : y + e ≠ 0 := by linarith
  have hd : HasDerivAt (fun s : ℝ => s / (s + e))
      ((1 * (y + e) - y * (1 + 0)) / (y + e) ^ 2) y :=
    (hasDerivAt_id y).div ((hasDerivAt_id y).add (hasDerivAt_const y e)) hye
  convert hd using 1
  ring

theorem phi_delta_hasDerivAt {h delta e y : ℝ} (he : 0 < e) (hy : 0 < y) :
    HasDerivAt (phi_delta h delta e)
      ((deriv b0_profile (y / delta) * (1 / delta) * zeta_cutoff h y +
          Real.smoothTransition (y / delta - 1) * deriv (zeta_cutoff h) y) * (y / (y + e)) +
        Real.smoothTransition (y / delta - 1) * zeta_cutoff h y * (e / (y + e) ^ 2)) y := by
  have hb : HasDerivAt b0_profile (deriv b0_profile (y / delta)) (y / delta) :=
    (Input2HeightCutoffProfile165.profile_differentiable (y / delta)).hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ => s / delta) (1 / delta) y :=
    (hasDerivAt_id y).div_const delta
  have h1 : HasDerivAt (b0_profile ∘ fun s : ℝ => s / delta)
      (deriv b0_profile (y / delta) * (1 / delta)) y :=
    hb.comp y hlin
  have h2 : HasDerivAt (zeta_cutoff h) (deriv (zeta_cutoff h) y) y :=
    (zeta_differentiable h y).hasDerivAt
  have h3 : HasDerivAt (fun s : ℝ => s / (s + e)) (e / (y + e) ^ 2) y :=
    r_hasDerivAt he hy
  exact (h1.mul h2).mul h3

theorem div_sq_add_le_one_div {y e : ℝ} (hy : 0 < y) (he : 0 < e) :
    e / (y + e) ^ 2 ≤ 1 / e := by
  have hye2 : 0 < (y + e) ^ 2 := by positivity
  rw [div_le_iff₀ hye2]
  have he1 : (1 / e) * e = 1 := one_div_mul_cancel he.ne'
  have he_pos : 0 < 1 / e := one_div_pos.mpr he
  have h_ident : (1 / e) * (y + e) ^ 2 = ((1 / e) * e) * e + (1 / e) * (y ^ 2 + 2 * y * e) := by ring
  have h_pos2 : 0 ≤ (1 / e) * (y ^ 2 + 2 * y * e) := by positivity
  rw [h_ident, he1, one_mul]
  linarith

theorem scaled_b0_deriv_bound {D delta y : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ t : ℝ, |deriv b0_profile t| ≤ D) (hdelta : 0 < delta) (hy : 0 < y) :
    |y / delta * deriv b0_profile (y / delta)| ≤ 2 * D := by
  have ht : 0 < y / delta := div_pos hy hdelta
  rw [abs_mul, abs_of_pos ht]
  by_cases h2 : 2 ≤ y / delta
  · have hz : deriv b0_profile (y / delta) = 0 :=
      Input2HeightCutoffProfile165.profile_deriv_eq_zero_of_two_le h2
    rw [hz, abs_zero, mul_zero]
    linarith
  · exact mul_le_mul (not_le.mp h2).le (hD _) (abs_nonneg _) (by norm_num)

theorem phi_delta_deriv_abs_le {h D L delta e y : ℝ}
    (hD0 : 0 ≤ D) (hD : ∀ t : ℝ, |deriv b0_profile t| ≤ D)
    (hL0 : 0 ≤ L) (hL : ∀ s : ℝ, |deriv (zeta_cutoff h) s| ≤ L)
    (hdelta : 0 < delta) (he : 0 < e) (hy : 0 < y) :
    |deriv (phi_delta h delta e) y| ≤ 2 * D / e + L + 1 / e := by
  rw [(phi_delta_hasDerivAt he hy).deriv]
  have h_re : ((deriv b0_profile (y / delta) * (1 / delta) * zeta_cutoff h y +
        Real.smoothTransition (y / delta - 1) * deriv (zeta_cutoff h) y) * (y / (y + e)) +
      Real.smoothTransition (y / delta - 1) * zeta_cutoff h y * (e / (y + e) ^ 2)) =
    (y / delta * deriv b0_profile (y / delta)) * (zeta_cutoff h y * (1 / (y + e))) +
      Real.smoothTransition (y / delta - 1) * deriv (zeta_cutoff h) y * (y / (y + e)) +
      Real.smoothTransition (y / delta - 1) * zeta_cutoff h y * (e / (y + e) ^ 2) := by ring
  rw [h_re]
  have hye_pos : 0 < y + e := by linarith
  obtain ⟨hz0, hz1⟩ := zeta_bounds h y
  have hb0 : 0 ≤ Real.smoothTransition (y / delta - 1) := Real.smoothTransition.nonneg _
  have hb1 : Real.smoothTransition (y / delta - 1) ≤ 1 := Real.smoothTransition.le_one _
  have ht1 : |(y / delta * deriv b0_profile (y / delta)) * (zeta_cutoff h y * (1 / (y + e)))| ≤
      2 * D / e := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hz0 (one_div_pos.mpr hye_pos).le)]
    have hsc := scaled_b0_deriv_bound hD0 hD hdelta hy
    have hze : zeta_cutoff h y * (1 / (y + e)) ≤ 1 * (1 / e) :=
      mul_le_mul hz1 (one_div_add_le_one_div hy he) (one_div_pos.mpr hye_pos).le zero_le_one
    calc |y / delta * deriv b0_profile (y / delta)| * (zeta_cutoff h y * (1 / (y + e)))
        ≤ (2 * D) * (1 * (1 / e)) :=
          mul_le_mul hsc hze (mul_nonneg hz0 (one_div_pos.mpr hye_pos).le) (by linarith)
      _ = 2 * D / e := by ring
  have ht2 : |Real.smoothTransition (y / delta - 1) * deriv (zeta_cutoff h) y * (y / (y + e))| ≤ L := by
    rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg (div_nonneg hy.le hye_pos.le)]
    have hr1 : y / (y + e) ≤ 1 := (div_le_one hye_pos).mpr (by linarith)
    have hbd1 : Real.smoothTransition (y / delta - 1) * |deriv (zeta_cutoff h) y| ≤ 1 * L :=
      mul_le_mul hb1 (hL y) (abs_nonneg _) zero_le_one
    calc Real.smoothTransition (y / delta - 1) * |deriv (zeta_cutoff h) y| * (y / (y + e))
        ≤ (1 * L) * 1 := mul_le_mul hbd1 hr1 (div_nonneg hy.le hye_pos.le) (by linarith)
      _ = L := by ring
  have ht3 : |Real.smoothTransition (y / delta - 1) * zeta_cutoff h y * (e / (y + e) ^ 2)| ≤ 1 / e := by
    have hdr0 : 0 ≤ e / (y + e) ^ 2 := by positivity
    have hnonneg : 0 ≤ Real.smoothTransition (y / delta - 1) * zeta_cutoff h y * (e / (y + e) ^ 2) :=
      mul_nonneg (mul_nonneg hb0 hz0) hdr0
    rw [abs_of_nonneg hnonneg]
    have hbz1 : Real.smoothTransition (y / delta - 1) * zeta_cutoff h y ≤ 1 * 1 :=
      mul_le_mul hb1 hz1 hz0 zero_le_one
    calc Real.smoothTransition (y / delta - 1) * zeta_cutoff h y * (e / (y + e) ^ 2)
        ≤ (1 * 1) * (1 / e) :=
          mul_le_mul hbz1 (div_sq_add_le_one_div hy he) hdr0 (by norm_num)
      _ = 1 / e := by ring
  have htri1 := abs_add_le
    ((y / delta * deriv b0_profile (y / delta)) * (zeta_cutoff h y * (1 / (y + e))) +
      Real.smoothTransition (y / delta - 1) * deriv (zeta_cutoff h) y * (y / (y + e)))
    (Real.smoothTransition (y / delta - 1) * zeta_cutoff h y * (e / (y + e) ^ 2))
  have htri2 := abs_add_le
    ((y / delta * deriv b0_profile (y / delta)) * (zeta_cutoff h y * (1 / (y + e))))
    (Real.smoothTransition (y / delta - 1) * deriv (zeta_cutoff h) y * (y / (y + e)))
  linarith

theorem delta_seq_pos {h : ℝ} (hh : 0 < h) (n : ℕ) : 0 < delta_seq h n := by
  dsimp [delta_seq]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  positivity

theorem eventually_two_le_div_delta_seq {h y : ℝ} (hh : 0 < h) (hy : 0 < y) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ≤ y / delta_seq h n := by
  obtain ⟨N, hN⟩ := exists_nat_ge (h / (6 * y))
  refine ⟨N, fun n hn => ?_⟩
  have hdn_pos : 0 < delta_seq h n := delta_seq_pos hh n
  rw [le_div_iff₀ hdn_pos]
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h6n : 0 < (6 * ((n : ℝ) + 1) : ℝ) := by positivity
  have h12n : (12 * ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
  have hmul : delta_seq h n * (12 * ((n : ℝ) + 1)) = h := by
    dsimp [delta_seq]
    exact div_mul_cancel₀ h h12n
  have h_arch : h ≤ (n : ℝ) * (6 * y) :=
    (div_le_iff₀ (by positivity)).mp (hN.trans (Nat.cast_le.mpr hn))
  have h_le : (2 * delta_seq h n) * (6 * ((n : ℝ) + 1)) ≤ y * (6 * ((n : ℝ) + 1)) := by
    calc (2 * delta_seq h n) * (6 * ((n : ℝ) + 1))
        = delta_seq h n * (12 * ((n : ℝ) + 1)) := by ring
      _ = h := hmul
      _ ≤ (n : ℝ) * (6 * y) := h_arch
      _ ≤ y * (6 * ((n : ℝ) + 1)) := by linarith
  exact le_of_mul_le_mul_right h_le h6n

theorem phi_seq_div_tendsto {h e y : ℝ} (hh : 0 < h) (hy : 0 < y) :
    Tendsto (fun n : ℕ => phi_delta h (delta_seq h n) e y / y) atTop
      (𝓝 (zeta_cutoff h y / (y + e))) := by
  obtain ⟨N, hN⟩ := eventually_two_le_div_delta_seq hh hy
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have h2 : 2 ≤ y / delta_seq h n := hN n hn
  rw [phi_delta_div_eq hy, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem phi_seq_deriv_tendsto {h e y : ℝ} (hh : 0 < h) (he : 0 < e) (hy : 0 < y) :
    Tendsto (fun n : ℕ => deriv (phi_delta h (delta_seq h n) e) y) atTop
      (𝓝 (deriv (zeta_cutoff h) y * (y / (y + e)) +
        zeta_cutoff h y * (e / (y + e) ^ 2))) := by
  obtain ⟨N, hN⟩ := eventually_two_le_div_delta_seq hh hy
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have h2 : 2 ≤ y / delta_seq h n := hN n hn
  rw [(phi_delta_hasDerivAt (delta := delta_seq h n) he hy).deriv]
  have hb1 : Real.smoothTransition (y / delta_seq h n - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hdb0 : deriv b0_profile (y / delta_seq h n) = 0 :=
    Input2HeightCutoffProfile165.profile_deriv_eq_zero_of_two_le h2
  rw [hb1, hdb0]
  ring

theorem regularized_height_tests (h : ℝ) (hh : 0 < h) :
  let zeta : ℝ → ℝ := fun y => 1 - Real.smoothTransition (3 * y / h - 1)
  ∃ L : ℝ, 0 ≤ L ∧
    ContDiff ℝ ∞ zeta ∧
    (∀ y : ℝ, 0 ≤ zeta y ∧ zeta y ≤ 1) ∧
    (∀ y : ℝ, y ≤ h / 3 → zeta y = 1) ∧
    (∀ y : ℝ, 2 * h / 3 ≤ y → zeta y = 0) ∧
    (∀ y : ℝ, |deriv zeta y| ≤ L) ∧
    ∀ e : ℝ, 0 < e →
      ∃ C : ℝ, 0 ≤ C ∧
        ∃ phi : ℕ → ℝ → ℝ,
          (∀ n : ℕ, ContDiff ℝ ∞ (phi n) ∧
            HasCompactSupport (phi n) ∧
            tsupport (phi n) ⊆ Ioo 0 h ∧
            (∀ y : ℝ, 0 ≤ phi n y ∧ phi n y ≤ 1)) ∧
          (∀ (n : ℕ) (y : ℝ), 0 < y →
            |phi n y / y| ≤ 1 / e ∧ |deriv (phi n) y| ≤ C) ∧
          (∀ y : ℝ, 0 < y →
            Tendsto (fun n : ℕ => phi n y / y) atTop
              (𝓝 (zeta y / (y + e)))) ∧
          (∀ y : ℝ, 0 < y →
            Tendsto (fun n : ℕ => deriv (phi n) y) atTop
              (𝓝 (deriv zeta y * (y / (y + e)) +
                zeta y * (e / (y + e) ^ 2)))) := by
  intro zeta
  obtain ⟨D, hD0, hD⟩ := Input2HeightCutoffProfile165.profile_deriv_bound
  have hL0 : 0 ≤ 3 * D / h := div_nonneg (by linarith) hh.le
  have hL : ∀ y : ℝ, |deriv zeta y| ≤ 3 * D / h :=
    fun y => zeta_deriv_bound hh hD y
  refine ⟨3 * D / h, hL0, zeta_contDiff h, zeta_bounds h,
    fun y hy => zeta_eq_one_of_le hh hy,
    fun y hy => zeta_eq_zero_of_le hh hy,
    hL, ?_⟩
  intro e he
  refine ⟨2 * D / e + 3 * D / h + 1 / e, by positivity,
    fun n => phi_delta h (delta_seq h n) e, ?_, ?_, ?_, ?_⟩
  · intro n
    have hdn : 0 < delta_seq h n := delta_seq_pos hh n
    exact ⟨phi_delta_contDiff hdn he,
      phi_delta_hasCompactSupport hh hdn,
      phi_delta_tsupport_subset_Ioo hh hdn,
      phi_delta_bounds hdn he⟩
  · intro n y hy
    have hdn : 0 < delta_seq h n := delta_seq_pos hh n
    exact ⟨phi_delta_div_abs_le he hy,
      phi_delta_deriv_abs_le hD0 hD hL0 hL hdn he hy⟩
  · intro y hy
    exact phi_seq_div_tendsto hh hy
  · intro y hy
    exact phi_seq_deriv_tendsto hh he hy

/-- Non-vacuity and T3 witness: at `h = 1, e = 1, n = 0`, `delta_seq 1 0 = 1 / 12` and
the constructed test satisfies `phi_0 (1 / 4) = 1 / 5`. -/
theorem phi_zero_at_quarter :
    phi_delta 1 (delta_seq 1 0) 1 (1 / 4) = 1 / 5 := by
  dsimp [phi_delta, delta_seq]
  have h1 : Real.smoothTransition ((1 / 4 : ℝ) / (1 / (12 * (((0 : ℕ) : ℝ) + 1))) - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have h2 : Real.smoothTransition (3 * (1 / 4 : ℝ) / 1 - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  rw [h1, h2]
  norm_num

end Input2RegularizedHeightTests180
