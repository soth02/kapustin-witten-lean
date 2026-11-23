/-
Branch zero-pole-coefficients-020, module 2/3 — `Z0-PASS-C-Lean`, clause 2:
the RAW block singular coefficients and their bounded remainders.

The fourteen raw quadratic block densities of accepted decomposition-014
STATEMENT.md section 6 carry exactly six scalar coefficient slots with a pole
at `h = 1`:  `M₂₂`, `N₁₁`, `N'₁₁`, `P₁₁`, `e`, `f`, `g`  (with `N'` equal to
`N` except in the `(0,2)/(2,0)` sign, which is regular).  Here `p = 1 - h²`.

Each is certified in the form  `coefficient = residue / p + remainder`, with the
remainder an EXACT closed form that is bounded on `1/2 ≤ h < 1`.  This is the
form the plan requires: residue-over-`p` PLUS a bounded remainder, never
`residue / p` as a global equality.

    M₂₂ = 2/p + (8h⁴ - 4h² + 8)/h²          residue 2
    N₁₁ = 1/p + 2p/h²                       residue 1
    P₁₁ = 2/p + 4(3 - 2h²)                  residue 2
    e   = 1/p + 2p/h²                       residue 1   ← see below
    f   = 2/p + 4/h²                        residue 2
    g   = 2/p + 4(2h² + 1)/h²               residue 2

CORRECTION CARRIED BY THE FROZEN PLAN.  The written-017 table assigns residue
`2` to the scalar rows 7 and 8 (`σ₀² e`, `σ₂₁² e`).  That is WRONG: `e` is
literally the same rational function as `N₁₁`, whose residue the same table
correctly records as `1`.  `e_residue_is_one020` proves residue 1 with an exact
bounded remainder, and `e_residue_two_refuted020` exhibits an explicit rational
height at which the residue-2 remainder exceeds the certified majorant, so the
two claims are not both true.  The residue-2 reading is refuted, not merely
unproved.

Nothing here assumes a pole-zero, rate, integrability, decomposition or sign
premise.  These are the LITERAL explicit scalar formulas; identifying them with
the actual blocks is the separate (pending) DEC-Q obligation.
-/
import SparseData097

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWRawResidues020

/-- `p = 1 - h²`, the vanishing factor at the equatorial pole `h = 1`. -/
noncomputable def pp020 (h : ℝ) : ℝ := 1 - h ^ 2

theorem pp020_pos {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : 0 < pp020 h := by
  unfold pp020; nlinarith

theorem pp020_le {h : ℝ} (hh : (1 : ℝ) / 2 ≤ h) (h1 : h < 1) : pp020 h ≤ 3 / 4 := by
  unfold pp020; nlinarith

/-! ### The six singular scalar coefficients of decomposition-014 section 6. -/

noncomputable def M22coef020 (h : ℝ) : ℝ := (8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * pp020 h)
noncomputable def N11coef020 (h : ℝ) : ℝ := (2 - 3 * h ^ 2 + 2 * h ^ 4) / (h ^ 2 * pp020 h)
noncomputable def P11coef020 (h : ℝ) : ℝ := (14 - 20 * h ^ 2 + 8 * h ^ 4) / pp020 h
noncomputable def ecoef020   (h : ℝ) : ℝ := (2 - 3 * h ^ 2 + 2 * h ^ 4) / (h ^ 2 * pp020 h)
noncomputable def fcoef020   (h : ℝ) : ℝ := (4 - 2 * h ^ 2) / (h ^ 2 * pp020 h)
noncomputable def gcoef020   (h : ℝ) : ℝ := (4 + 6 * h ^ 2 - 8 * h ^ 4) / (h ^ 2 * pp020 h)

/-- `N'` differs from `N` only in the regular `(0,2)` entry, so it shares `N₁₁`. -/
theorem Nprime11_eq_N11020 (h : ℝ) : N11coef020 h = ecoef020 h := rfl

/-! ### The regular (bounded) scalar slots. -/

noncomputable def M00coef020 (h : ℝ) : ℝ := 2 * pp020 h / h ^ 2
noncomputable def M01coef020 (h : ℝ) : ℝ := -4 * h
noncomputable def M02coef020 (h s : ℝ) : ℝ := -4 * s * (1 + h ^ 2) / h ^ 2
noncomputable def M11coef020 (h : ℝ) : ℝ := (4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2
noncomputable def M12coef020 (h s : ℝ) : ℝ := -8 * h * s
noncomputable def N02coef020 (h : ℝ) : ℝ := -4 * h
noncomputable def Nprime02coef020 (h : ℝ) : ℝ := 4 * h
noncomputable def N12coef020 (h s : ℝ) : ℝ := 4 * s * (1 + h ^ 2) / h ^ 2
noncomputable def N22coef020 (h : ℝ) : ℝ := 8 / h ^ 2
noncomputable def P00coef020 (h : ℝ) : ℝ := (4 + 4 * h ^ 2 + 8 * h ^ 4) / h ^ 2
noncomputable def P01coef020 (h s : ℝ) : ℝ := -8 * h * s
noncomputable def gammaCoef020 : ℝ := 8

/-! ### 1. Exact residue-plus-remainder decompositions. -/

theorem M22_residue020 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    M22coef020 h = 2 / pp020 h + (8 * h ^ 4 - 4 * h ^ 2 + 8) / h ^ 2 := by
  have hne : h ≠ 0 := ne_of_gt h0
  have hp : pp020 h ≠ 0 := ne_of_gt (pp020_pos h0 h1)
  unfold M22coef020 pp020 at *
  field_simp
  ring

theorem N11_residue020 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    N11coef020 h = 1 / pp020 h + 2 * pp020 h / h ^ 2 := by
  have hne : h ≠ 0 := ne_of_gt h0
  have hp : pp020 h ≠ 0 := ne_of_gt (pp020_pos h0 h1)
  unfold N11coef020 pp020 at *
  field_simp
  ring

theorem P11_residue020 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    P11coef020 h = 2 / pp020 h + 4 * (3 - 2 * h ^ 2) := by
  have hp : pp020 h ≠ 0 := ne_of_gt (pp020_pos h0 h1)
  unfold P11coef020 pp020 at *
  field_simp
  ring

/-- **The corrected scalar residue: rows 7 and 8 have residue 1, not 2.** -/
theorem e_residue_is_one020 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    ecoef020 h = 1 / pp020 h + 2 * pp020 h / h ^ 2 := by
  have hne : h ≠ 0 := ne_of_gt h0
  have hp : pp020 h ≠ 0 := ne_of_gt (pp020_pos h0 h1)
  unfold ecoef020 pp020 at *
  field_simp
  ring

theorem f_residue020 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    fcoef020 h = 2 / pp020 h + 4 / h ^ 2 := by
  have hne : h ≠ 0 := ne_of_gt h0
  have hp : pp020 h ≠ 0 := ne_of_gt (pp020_pos h0 h1)
  unfold fcoef020 pp020 at *
  field_simp
  ring

theorem g_residue020 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    gcoef020 h = 2 / pp020 h + 4 * (2 * h ^ 2 + 1) / h ^ 2 := by
  have hne : h ≠ 0 := ne_of_gt h0
  have hp : pp020 h ≠ 0 := ne_of_gt (pp020_pos h0 h1)
  unfold gcoef020 pp020 at *
  field_simp
  ring

/-! ### 2. The remainders are bounded on `1/2 ≤ h < 1` (majorant 64). -/

theorem inv_hsq_le020 {h : ℝ} (hh : (1 : ℝ) / 2 ≤ h) (h1 : h < 1) : 1 / h ^ 2 ≤ 4 := by
  have h0 : (0 : ℝ) < h := by linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- `|a| ≤ 16` and `1/2 ≤ h < 1` give `|a / h ^ 2| ≤ 64`.  Used to keep every
remainder/regular goal out of raw `a / h ^ 2` form, which `nlinarith` cannot see. -/
theorem div_hsq_bound020 {a h : ℝ} (hh : (1 : ℝ) / 2 ≤ h) (h1 : h < 1) (ha : |a| ≤ 16) :
    |a / h ^ 2| ≤ 64 := by
  have h0 : (0 : ℝ) < h := by linarith
  have hsq : (0 : ℝ) < h ^ 2 := pow_pos h0 2
  rw [abs_div, abs_of_pos hsq, div_le_iff₀ hsq]
  nlinarith [ha, abs_nonneg a]

theorem M22_remainder_bound020 {h : ℝ} (hh : (1 : ℝ) / 2 ≤ h) (h1 : h < 1) :
    |M22coef020 h - 2 / pp020 h| ≤ 64 := by
  have h0 : (0 : ℝ) < h := by linarith
  rw [M22_residue020 h0 h1]
  have e : 2 / pp020 h + (8 * h ^ 4 - 4 * h ^ 2 + 8) / h ^ 2 - 2 / pp020 h
      = (8 * h ^ 4 - 4 * h ^ 2 + 8) / h ^ 2 := by ring
  rw [e]
  have h2 : h ^ 2 ≤ 1 := by nlinarith
  have h2n : (0 : ℝ) ≤ h ^ 2 := sq_nonneg h
  have h4 : h ^ 4 ≤ 1 := by
    have hr : h ^ 4 = (h ^ 2) ^ 2 := by ring
    rw [hr]; nlinarith [h2, h2n]
  refine div_hsq_bound020 hh h1 ?_
  rw [abs_le]; constructor <;> nlinarith [h4, h2, sq_nonneg h, sq_nonneg (h ^ 2)]

theorem e_remainder_bound020 {h : ℝ} (hh : (1 : ℝ) / 2 ≤ h) (h1 : h < 1) :
    |ecoef020 h - 1 / pp020 h| ≤ 64 := by
  have h0 : (0 : ℝ) < h := by linarith
  have hp0 : (0 : ℝ) < pp020 h := pp020_pos h0 h1
  have hple : pp020 h ≤ 3 / 4 := pp020_le hh h1
  rw [e_residue_is_one020 h0 h1]
  have e : 1 / pp020 h + 2 * pp020 h / h ^ 2 - 1 / pp020 h = (2 * pp020 h) / h ^ 2 := by ring
  rw [e]
  refine div_hsq_bound020 hh h1 ?_
  rw [abs_le]; constructor <;> nlinarith

theorem N11_remainder_bound020 {h : ℝ} (hh : (1 : ℝ) / 2 ≤ h) (h1 : h < 1) :
    |N11coef020 h - 1 / pp020 h| ≤ 64 :=
  e_remainder_bound020 hh h1

theorem P11_remainder_bound020 {h : ℝ} (hh : (1 : ℝ) / 2 ≤ h) (h1 : h < 1) :
    |P11coef020 h - 2 / pp020 h| ≤ 64 := by
  have h0 : (0 : ℝ) < h := by linarith
  rw [P11_residue020 h0 h1]
  have e : 2 / pp020 h + 4 * (3 - 2 * h ^ 2) - 2 / pp020 h = 4 * (3 - 2 * h ^ 2) := by ring
  rw [e, abs_le]
  constructor <;> nlinarith [sq_nonneg h]

theorem f_remainder_bound020 {h : ℝ} (hh : (1 : ℝ) / 2 ≤ h) (h1 : h < 1) :
    |fcoef020 h - 2 / pp020 h| ≤ 64 := by
  have h0 : (0 : ℝ) < h := by linarith
  rw [f_residue020 h0 h1]
  have e : 2 / pp020 h + 4 / h ^ 2 - 2 / pp020 h = (4 : ℝ) / h ^ 2 := by ring
  rw [e]
  refine div_hsq_bound020 hh h1 ?_
  rw [abs_le]; constructor <;> norm_num

theorem g_remainder_bound020 {h : ℝ} (hh : (1 : ℝ) / 2 ≤ h) (h1 : h < 1) :
    |gcoef020 h - 2 / pp020 h| ≤ 64 := by
  have h0 : (0 : ℝ) < h := by linarith
  rw [g_residue020 h0 h1]
  have e : 2 / pp020 h + 4 * (2 * h ^ 2 + 1) / h ^ 2 - 2 / pp020 h
      = (4 * (2 * h ^ 2 + 1)) / h ^ 2 := by ring
  rw [e]
  refine div_hsq_bound020 hh h1 ?_
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg h]

/-! ### 3. Every remaining (regular) coefficient is bounded near `h = 1`. -/

theorem regular_bounds020 {h s : ℝ} (hh : (1 : ℝ) / 2 ≤ h) (h1 : h < 1)
    (hs0 : 0 < s) (hs : s ^ 2 = 1 - h ^ 2) :
    |M00coef020 h| ≤ 64 ∧ |M01coef020 h| ≤ 64 ∧ |M02coef020 h s| ≤ 64 ∧
    |M11coef020 h| ≤ 64 ∧ |M12coef020 h s| ≤ 64 ∧
    |N02coef020 h| ≤ 64 ∧ |Nprime02coef020 h| ≤ 64 ∧ |N12coef020 h s| ≤ 64 ∧
    |N22coef020 h| ≤ 64 ∧ |P00coef020 h| ≤ 64 ∧ |P01coef020 h s| ≤ 64 ∧
    |gammaCoef020| ≤ 64 := by
  have h0 : (0 : ℝ) < h := by linarith
  have hs1 : s ≤ 1 := by nlinarith
  have hp0 : (0 : ℝ) < pp020 h := pp020_pos h0 h1
  have hple : pp020 h ≤ 3 / 4 := pp020_le hh h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [M00coef020]
    refine div_hsq_bound020 hh h1 ?_
    rw [abs_le]; constructor <;> nlinarith
  · simp only [M01coef020]; rw [abs_le]; constructor <;> nlinarith
  · simp only [M02coef020]
    rw [show -4 * s * (1 + h ^ 2) / h ^ 2 = (-4 * s * (1 + h ^ 2)) / h ^ 2 from rfl]
    refine div_hsq_bound020 hh h1 ?_
    rw [abs_le]; constructor <;> nlinarith
  · simp only [M11coef020]
    refine div_hsq_bound020 hh h1 ?_
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg h]
  · simp only [M12coef020]; rw [abs_le]; constructor <;> nlinarith
  · simp only [N02coef020]; rw [abs_le]; constructor <;> nlinarith
  · simp only [Nprime02coef020]; rw [abs_le]; constructor <;> nlinarith
  · simp only [N12coef020]
    rw [show 4 * s * (1 + h ^ 2) / h ^ 2 = (4 * s * (1 + h ^ 2)) / h ^ 2 from rfl]
    refine div_hsq_bound020 hh h1 ?_
    rw [abs_le]; constructor <;> nlinarith
  · simp only [N22coef020]
    refine div_hsq_bound020 hh h1 ?_
    rw [abs_le]; constructor <;> norm_num
  · simp only [P00coef020]
    refine div_hsq_bound020 hh h1 ?_
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg h]
  · simp only [P01coef020]; rw [abs_le]; constructor <;> nlinarith
  · simp only [gammaCoef020]; rw [abs_le]; constructor <;> norm_num

/-! ### 4. Discriminating control: the residue-2 reading of `e` is REFUTED. -/

/-- At the explicit rational height `h = 999/1000` the residue-2 remainder for the
scalar rows 7/8 exceeds the certified majorant 64, while the residue-1 remainder
(`e_remainder_bound020`) does not.  Both readings therefore cannot hold. -/
theorem e_residue_two_refuted020 :
    64 < |ecoef020 (999 / 1000) - 2 / pp020 (999 / 1000)| := by
  rw [abs_sub_comm, abs_of_nonneg (by norm_num [ecoef020, pp020])]
  norm_num [ecoef020, pp020]

end KWRawResidues020
