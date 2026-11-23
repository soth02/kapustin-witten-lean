import OneSided419
/-! Job 431: the scalar C^1 profile of `u2` on the one-sided weight. `S = rS1^(-mu) y^2` on `(0,4)` is
`y^(2-mu)` near the floor: C^1 (Mathlib `contDiff_rpow_const_of_le`) but not C^2 for `0 < mu < 1`; the weighted
derivative `rS1 * S' = (2-mu) y^(2-mu)` near the floor is again C^1. Both are cut off to compact support. -/
noncomputable section
open Set Filter
open scoped Topology

namespace KWOneSidedU2431
open KWOneSided419

/-- Scalar C^1 datum: `S = rS1^(-mu) y^2` and `T = rS1 * S'` on `(0,4)`, both globally C^1, compact support. -/
def U2Prof (mu : ℝ) : Prop :=
  ∃ S T : ℝ → ℝ, HasCompactSupport S ∧ ContDiff ℝ 1 S ∧ HasCompactSupport T ∧ ContDiff ℝ 1 T ∧
    (∀ y : ℝ, 0 < y → y < 4 → S y = rS1 y ^ (-mu) * y ^ 2) ∧
    (∀ y : ℝ, 0 < y → y < 4 → T y = rS1 y * deriv S y)

noncomputable def chi1 (y : ℝ) : ℝ := Real.smoothTransition (4 * y - 2)
noncomputable def chi2 (y : ℝ) : ℝ := Real.smoothTransition (8 * y - 2)
noncomputable def bet : ContDiffBump (2 : ℝ) := ⟨5/2, 3, by norm_num, by norm_num⟩

theorem chi1_cd {n : ℕ∞} : ContDiff ℝ n chi1 :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
theorem chi2_cd {n : ℕ∞} : ContDiff ℝ n chi2 :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
theorem chi1_zero {y : ℝ} (h : y ≤ 1/2) : chi1 y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
theorem chi1_one {y : ℝ} (h : 3/4 ≤ y) : chi1 y = 1 := Real.smoothTransition.one_of_one_le (by linarith)
theorem chi2_zero {y : ℝ} (h : y ≤ 1/4) : chi2 y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
theorem chi2_one {y : ℝ} (h : 3/8 ≤ y) : chi2 y = 1 := Real.smoothTransition.one_of_one_le (by linarith)
theorem bet_one {y : ℝ} (h0 : -1/2 ≤ y) (h4 : y ≤ 9/2) : bet y = 1 :=
  bet.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> norm_num [bet] <;> linarith)

/-- The interior piece `rS1^(-mu) y^2`. -/
noncomputable def Aint (mu : ℝ) (y : ℝ) : ℝ := rS1 y ^ (-mu) * y ^ 2

theorem Aint_cda (mu : ℝ) {x : ℝ} (hx : 0 < x) {n : ℕ∞} : ContDiffAt ℝ n (Aint mu) x :=
  ((rS1_contDiff.contDiffAt).rpow_const_of_ne (rS1_pos hx).ne').mul (contDiffAt_id.pow 2)

theorem Aint_floor (mu : ℝ) {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) : Aint mu y = y ^ (2 - mu) := by
  rw [Aint, rS1_lo h1, show (2:ℝ) - mu = -mu + 2 by ring, Real.rpow_add h0, Real.rpow_two]

noncomputable def coreS (mu : ℝ) (y : ℝ) : ℝ := (1 - chi1 y) * y ^ (2 - mu) + chi1 y * Aint mu y
noncomputable def Sprof (mu : ℝ) (y : ℝ) : ℝ := bet y * coreS mu y

/-- `chi1 * Aint` is smooth: zero near `y < 1/2`, `Aint` smooth at `y > 0`. -/
theorem chiA_cd (mu : ℝ) {n : ℕ∞} : ContDiff ℝ n (fun y => chi1 y * Aint mu y) := by
  rw [contDiff_iff_contDiffAt]; intro x
  rcases lt_or_le x (1/2) with hx | hx
  · refine contDiffAt_const (c := (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hx] with z hz
    rw [chi1_zero (le_of_lt hz), zero_mul]
  · exact (chi1_cd.contDiffAt).mul (Aint_cda mu (by linarith))

theorem Sprof_cd1 {mu : ℝ} (hmu : mu ≤ 1) : ContDiff ℝ 1 (Sprof mu) := by
  have hr : ContDiff ℝ 1 (fun y : ℝ => y ^ (2 - mu)) := by
    have := Real.contDiff_rpow_const_of_le (p := 2 - mu) (n := 1) (by push_cast; linarith)
    simpa using this
  exact bet.contDiff.mul (((contDiff_const.sub chi1_cd).mul hr).add (chiA_cd mu))

theorem Sprof_cda {mu : ℝ} {x : ℝ} (hx : 0 < x) {n : ℕ∞} : ContDiffAt ℝ n (Sprof mu) x :=
  (bet.contDiff.contDiffAt).mul ((((contDiffAt_const.sub chi1_cd.contDiffAt).mul
    (Real.contDiffAt_rpow_const_of_ne hx.ne')).add ((chiA_cd mu).contDiffAt)))

theorem Sprof_eq {mu : ℝ} {y : ℝ} (h0 : 0 < y) (h4 : y < 4) : Sprof mu y = rS1 y ^ (-mu) * y ^ 2 := by
  rw [Sprof, bet_one (by linarith) (by linarith), one_mul, coreS]
  rcases le_or_lt y 1 with h1 | h1
  · rw [← Aint_floor mu h0 h1]; unfold Aint; ring
  · rw [chi1_one (by linarith)]; unfold Aint; ring

/-- Near the floor `Sprof = y^(2-mu)`. -/
theorem Sprof_floor_ev {mu : ℝ} {y : ℝ} (h0 : 0 < y) (h1 : y < 1/2) :
    Sprof mu =ᶠ[𝓝 y] fun z => z ^ (2 - mu) := by
  filter_upwards [Ioo_mem_nhds (show (-1/2 : ℝ) < y by linarith) h1] with z hz
  rw [Sprof, bet_one (by linarith [hz.1]) (by linarith [hz.2]), one_mul, coreS, chi1_zero hz.2.le]
  ring

noncomputable def Tprof (mu : ℝ) (y : ℝ) : ℝ :=
  bet y * ((1 - chi2 y) * ((2 - mu) * y ^ (2 - mu)) + chi2 y * (rS1 y * deriv (Sprof mu) y))

theorem chiT_cd (mu : ℝ) : ContDiff ℝ 1 (fun y => chi2 y * (rS1 y * deriv (Sprof mu) y)) := by
  rw [contDiff_iff_contDiffAt]; intro x
  rcases lt_or_le x (1/4) with hx | hx
  · refine contDiffAt_const (c := (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hx] with z hz
    rw [chi2_zero (le_of_lt hz), zero_mul]
  · have h2 : ContDiffAt ℝ 2 (Sprof mu) x := Sprof_cda (by linarith)
    have hd : ContDiffAt ℝ 1 (deriv (Sprof mu)) x :=
      (h2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact (chi2_cd.contDiffAt).mul ((rS1_contDiff.contDiffAt).mul hd)

theorem Tprof_cd1 {mu : ℝ} (hmu : mu ≤ 1) : ContDiff ℝ 1 (Tprof mu) := by
  have hr : ContDiff ℝ 1 (fun y : ℝ => y ^ (2 - mu)) := by
    have := Real.contDiff_rpow_const_of_le (p := 2 - mu) (n := 1) (by push_cast; linarith)
    simpa using this
  exact bet.contDiff.mul (((contDiff_const.sub chi2_cd).mul (contDiff_const.mul hr)).add (chiT_cd mu))

theorem Tprof_eq {mu : ℝ} {y : ℝ} (h0 : 0 < y) (h4 : y < 4) :
    Tprof mu y = rS1 y * deriv (Sprof mu) y := by
  rw [Tprof, bet_one (by linarith) (by linarith), one_mul]
  rcases lt_or_le y (3/8) with h1 | h1
  · have hd : deriv (Sprof mu) y = (2 - mu) * y ^ (2 - mu - 1) := by
      rw [(Sprof_floor_ev h0 (by linarith)).deriv_eq]
      exact (Real.hasDerivAt_rpow_const (Or.inl h0.ne')).deriv
    rw [hd, rS1_lo (by linarith), Real.rpow_sub_one h0.ne']
    field_simp
    ring
  · rw [chi2_one h1]; ring

theorem u2Prof_of_le_one {mu : ℝ} (hmu : mu ≤ 1) : U2Prof mu :=
  ⟨Sprof mu, Tprof mu, bet.hasCompactSupport.mul_right, Sprof_cd1 hmu, bet.hasCompactSupport.mul_right,
    Tprof_cd1 hmu, fun _ h0 h4 => Sprof_eq h0 h4, fun _ h0 h4 => Tprof_eq h0 h4⟩

end KWOneSidedU2431
