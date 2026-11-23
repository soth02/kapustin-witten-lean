/-
Branch actual-x-current-007 (B2): the ACTUAL X-current endpoint certificate.

  JX(h) = 2*n * sum_i sum_j vMer086 p r h i * X096 h i j * uMer086 p r h j

on the ORIGINAL hypotheses (n : ℤ, 2 ≤ n, PairCore084 p, 0 < r, Mode084 n p r):

  * a UNIFORM finite entry bound  |X096 h i j| ≤ 1  on 0 < h < 1;
  * Tendsto JX (nhdsWithin 1 (Iio 1)) (nhds 0);
  * an explicit equatorial collar on which JX vanishes identically.

Suppliers (frozen b2 dependency-resolution.json roots ONLY):
  * KWCoupAll097X.X096_eq_Xtab097        -- accepted universal actual/table identity
  * KWHighJoin093.high_mode_actual_admission093 -- accepted actual high-mode class

No premise is added, no peer/branch output is consumed, no table-only current.
-/
import CouplingXAll097
import HighJoin093

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

noncomputable section

namespace KWXCurrent007

open Set Filter Topology
open KWPhysK2096 KWSparse097 KWInteger084 KWData086 KWHigh093

/-! ### 1.  The literal table takes only five shapes (one 49-branch split). -/

/-! ### 2.  The chart radius `s = sqrt (1 - h^2)`. -/

theorem sq096_pos007 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : 0 < sq096 h := by
  have hx : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  simpa [sq096] using Real.sqrt_pos.mpr hx

theorem sq096_sq007 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : sq096 h ^ 2 = 1 - h ^ 2 := by
  have hx : (0:ℝ) ≤ 1 - h ^ 2 := by nlinarith
  simpa [sq096] using Real.sq_sqrt hx

theorem sq096_lt_one007 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : sq096 h < 1 := by
  have hp := sq096_pos007 h0 h1
  have hq := sq096_sq007 h0 h1
  nlinarith

/-- The apparent `1/s` pole cancels exactly: the singular table shape is `-s`. -/
theorem sing_eq007 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 / sq096 h - (1 : ℝ) / sq096 h = -sq096 h := by
  have hp := (sq096_pos007 h0 h1).ne'
  have hq := sq096_sq007 h0 h1
  field_simp
  nlinarith [hq]

theorem sing_eq007' {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    -h ^ 2 / sq096 h + (1 : ℝ) / sq096 h = sq096 h := by
  have hx : -h ^ 2 / sq096 h + (1 : ℝ) / sq096 h
      = -(h ^ 2 / sq096 h - (1 : ℝ) / sq096 h) := by ring
  rw [hx, sing_eq007 h0 h1, neg_neg]

/-! ### 3.  The uniform finite entry bound for the ACTUAL matrix. -/

/-- The frozen literal table entry bound, as a pure `Fin 24 x Fin 24` case
analysis discharged by `assumption` (packet 062 pattern).  The 49-branch
generated-matcher `split` route is NOT usable: splitter generation resets
`maxHeartbeats` to the default and times out at `whnf`. -/
theorem xtab_abs_le007 {h s : ℝ}
    (hz : |(0:ℝ)| ≤ 1) (hh : |h| ≤ 1) (hn : |(-h)| ≤ 1)
    (hd : |h ^ 2 / s - (1:ℝ) / s| ≤ 1) (hd' : |-h ^ 2 / s + (1:ℝ) / s| ≤ 1)
    (i j : Fin 24) : |Xtab097N i.val j.val h s| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> assumption

/-- **Uniform finite entry bound, card bound `1`, proved for the ACTUAL `X096`.** -/
theorem x096_abs_le_one007 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (i j : Fin 24) :
    |X096 h i j| ≤ 1 := by
  have hm1 : (-1:ℝ) < h := by linarith
  have hp := sq096_pos007 h0 h1
  have hs1 := sq096_lt_one007 h0 h1
  rw [KWCoupAll097X.X096_eq_Xtab097 hm1 h1, Xtab097_def]
  refine xtab_abs_le007 ?_ ?_ ?_ ?_ ?_ i j
  · simp
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_neg, abs_le]; constructor <;> linarith
  · rw [sing_eq007 h0 h1, abs_neg, abs_le]; constructor <;> linarith
  · rw [sing_eq007' h0 h1, abs_le]; constructor <;> linarith

/-! ### 4.  The two named early-gate entries. -/

theorem x096_entry_0_15_007 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    X096 h 0 15 = Real.sqrt (1 - h ^ 2) := by
  have hm1 : (-1:ℝ) < h := by linarith
  rw [KWCoupAll097X.X096_eq_Xtab097 hm1 h1, Xtab097_def]
  show -h ^ 2 / sq096 h + (1:ℝ) / sq096 h = Real.sqrt (1 - h ^ 2)
  rw [sing_eq007' h0 h1]; rfl

theorem x096_entry_0_21_007 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    X096 h 0 21 = h := by
  have hm1 : (-1:ℝ) < h := by linarith
  rw [KWCoupAll097X.X096_eq_Xtab097 hm1 h1, Xtab097_def]
  rfl

/-! ### 5.  The literal coupling current. -/

/-- The literal B2 current `JX(h)` on the ACTUAL 24-coordinate meridians. -/
noncomputable def JX007 (n : ℤ) (p : Pair084) (r h : ℝ) : ℝ :=
  2 * (n : ℝ) * ∑ i : Fin 24, ∑ j : Fin 24,
    vMer086 p r h i * X096 h i j * uMer086 p r h j

/-! ### 6.  The primary target. -/

/-- **Branch actual-x-current-007 primary target `B2`.**

On the ORIGINAL hypotheses the actual coupling current tends to `0` at the pole
filter AND vanishes identically on an explicit equatorial collar. -/
theorem actual_x_current007
    (n : ℤ) (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n p r) :
    Filter.Tendsto (JX007 n p r) (nhdsWithin 1 (Set.Iio (1:ℝ))) (nhds 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ h ∈ Set.Ioo (0:ℝ) δ, JX007 n p r h = 0 := by
  obtain ⟨-, hclass⟩ :=
    KWHighJoin093.high_mode_actual_admission093 n p hp r hr hn hm
  obtain ⟨-, ⟨δ, hδ0, hδ1, hcollar⟩, -, hlim, -, -⟩ := hclass
  constructor
  · -- (a) the pole limit
    have hev : ∀ᶠ x : ℝ in nhdsWithin (1:ℝ) (Set.Iio (1:ℝ)), 0 < x ∧ x < 1 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
          (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)), self_mem_nhdsWithin] with x hx hx'
      exact ⟨hx, hx'⟩
    have hterm : ∀ i j : Fin 24,
        Filter.Tendsto (fun x : ℝ => vMer086 p r x i * X096 x i j * uMer086 p r x j)
          (nhdsWithin (1:ℝ) (Set.Iio (1:ℝ))) (nhds 0) := by
      intro i j
      have hb : ∀ᶠ x : ℝ in nhdsWithin (1:ℝ) (Set.Iio (1:ℝ)),
          ‖vMer086 p r x i * X096 x i j * uMer086 p r x j‖
            ≤ |vMer086 p r x i| * |uMer086 p r x j| := by
        filter_upwards [hev] with x hx
        have hX := x096_abs_le_one007 hx.1 hx.2 i j
        have hv : (0:ℝ) ≤ |vMer086 p r x i| := abs_nonneg _
        have hu : (0:ℝ) ≤ |uMer086 p r x j| := abs_nonneg _
        calc ‖vMer086 p r x i * X096 x i j * uMer086 p r x j‖
            = |vMer086 p r x i| * |X096 x i j| * |uMer086 p r x j| := by
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
          _ ≤ |vMer086 p r x i| * 1 * |uMer086 p r x j| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hv) hu
          _ = |vMer086 p r x i| * |uMer086 p r x j| := by ring
      refine squeeze_zero_norm' hb ?_
      have hv := (hlim i).2.abs
      have hu := (hlim j).1.abs
      simpa using hv.mul hu
    have hinner : ∀ i : Fin 24,
        Filter.Tendsto (fun x : ℝ => ∑ j : Fin 24,
            vMer086 p r x i * X096 x i j * uMer086 p r x j)
          (nhdsWithin (1:ℝ) (Set.Iio (1:ℝ))) (nhds 0) := by
      intro i
      have := tendsto_finset_sum (Finset.univ : Finset (Fin 24)) (fun j _ => hterm i j)
      simpa using this
    have hsum : Filter.Tendsto (fun x : ℝ => ∑ i : Fin 24, ∑ j : Fin 24,
        vMer086 p r x i * X096 x i j * uMer086 p r x j)
          (nhdsWithin (1:ℝ) (Set.Iio (1:ℝ))) (nhds 0) := by
      have := tendsto_finset_sum (Finset.univ : Finset (Fin 24)) (fun i _ => hinner i)
      simpa using this
    simpa [JX007] using hsum.const_mul (2 * (n : ℝ))
  · -- (b) the shared equatorial collar
    refine ⟨δ, hδ0, hδ1, fun h hh => ?_⟩
    have hz : ∀ i : Fin 24, ∀ j : Fin 24,
        vMer086 p r h i * X096 h i j * uMer086 p r h j = 0 := by
      intro i j
      rw [(hcollar h hh j).1, mul_zero]
    simp only [JX007, hz, Finset.sum_const_zero, mul_zero]


/-! ### 7.  Non-vacuity control (frozen plan's discriminating test). -/

/-- **CONTROL.**  The SAME bilinear expression built from generic constant unit
coordinate vectors `v = e0`, `u = e21` (which are NOT asserted to be admitted
actual fields) equals `2*h` and tends to `2`, not `0`.  So the primary theorem's
conclusion really uses the accepted 093 actual decay hypothesis and is not an
artefact of `X096` vanishing near the pole. -/
theorem control_unit_summand_tendsto_two007 :
    Filter.Tendsto (fun x : ℝ => 2 * X096 x 0 21)
      (nhdsWithin (1:ℝ) (Set.Iio (1:ℝ))) (nhds 2) := by
  have hev : ∀ᶠ x : ℝ in nhdsWithin (1:ℝ) (Set.Iio (1:ℝ)),
      2 * x = 2 * X096 x 0 21 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)), self_mem_nhdsWithin] with x hx hx'
    rw [x096_entry_0_21_007 hx hx']
  have hlin : Filter.Tendsto (fun x : ℝ => 2 * x)
      (nhdsWithin (1:ℝ) (Set.Iio (1:ℝ))) (nhds 2) := by
    have : Filter.Tendsto (fun x : ℝ => 2 * x) (nhds (1:ℝ)) (nhds 2) := by
      simpa using (continuous_const.mul continuous_id).tendsto (1:ℝ)
    exact this.mono_left nhdsWithin_le_nhds
  exact Filter.Tendsto.congr' hev hlin

end KWXCurrent007

#check @KWXCurrent007.xtab_abs_le007
#check @KWXCurrent007.x096_abs_le_one007
#check @KWXCurrent007.x096_entry_0_15_007
#check @KWXCurrent007.x096_entry_0_21_007
#check @KWXCurrent007.actual_x_current007
#print axioms KWXCurrent007.actual_x_current007
#print axioms KWXCurrent007.x096_abs_le_one007
#print axioms KWXCurrent007.control_unit_summand_tendsto_two007
