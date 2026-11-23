import Xbar367
import Exponent367
import Mathlib.MeasureTheory.Integral.Pi
/-! Job 385 first test: the 1-D weighted integrability `∫_0^4 rS(y)^(2(mu-lam)-1) dy < ∞` for `lam < mu`
(both faces), via `min(y,4-y) ≤ rS y ≤ 4` on `(0,4)` (Carriers268.lean:69-70 convex-combination form). -/
noncomputable section
open Set Filter MeasureTheory

namespace KWMW385F
open KWMW268

theorem rS_ge_left {y : ℝ} (hle : y ≤ 4 - y) : y ≤ rS y := by
  have s0 := Real.smoothTransition.nonneg (y - 2)
  have s1 := Real.smoothTransition.le_one (y - 2)
  unfold rS; nlinarith

theorem rS_ge_right {y : ℝ} (hle : 4 - y ≤ y) : 4 - y ≤ rS y := by
  have s0 := Real.smoothTransition.nonneg (y - 2)
  have s1 := Real.smoothTransition.le_one (y - 2)
  unfold rS; nlinarith

theorem rS_le_four {y : ℝ} (h0 : 0 < y) (h4 : y < 4) : rS y ≤ 4 := by
  have s0 := Real.smoothTransition.nonneg (y - 2)
  have s1 := Real.smoothTransition.le_one (y - 2)
  unfold rS; nlinarith

/-- Majorant: `rS y ^ e ≤ y^e + (4-y)^e + 4^e` on `(0,4)`, any real `e`. -/
theorem rS_rpow_le {y : ℝ} (e : ℝ) (h0 : 0 < y) (h4 : y < 4) :
    rS y ^ e ≤ y ^ e + (4 - y) ^ e + (4:ℝ) ^ e := by
  have hr := rS_pos h0 h4
  have a1 := Real.rpow_nonneg h0.le e
  have a2 := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ 4 - y) e
  have a3 := Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 4) e
  rcases le_or_lt 0 e with he | he
  · have := Real.rpow_le_rpow hr.le (rS_le_four h0 h4) he; linarith
  · rcases le_total y (4 - y) with hy | hy
    · have := Real.rpow_le_rpow_of_exponent_nonpos h0 (rS_ge_left hy) he.le; linarith
    · have := Real.rpow_le_rpow_of_exponent_nonpos (by linarith) (rS_ge_right hy) he.le; linarith

theorem majorant_integrableOn {e : ℝ} (he : -1 < e) :
    IntegrableOn (fun y : ℝ => y ^ e + (4 - y) ^ e + (4:ℝ) ^ e) (Ioo (0:ℝ) 4) := by
  have h1 : IntervalIntegrable (fun y : ℝ => y ^ e) volume 0 4 := intervalIntegral.intervalIntegrable_rpow' he
  have h2 : IntervalIntegrable (fun y : ℝ => (4 - y) ^ e) volume 0 4 := by
    have := (intervalIntegral.intervalIntegrable_rpow' he (a := 0) (b := 4)).comp_sub_left 4
    simpa using this.symm
  have h3 : IntervalIntegrable (fun _ : ℝ => (4:ℝ) ^ e) volume 0 4 := intervalIntegrable_const
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ) ≤ 4)).1 ((h1.add h2).add h3)

/-- First test: `rS^(2(mu-lam)-1)` is integrable on `(0,4)` for `lam < mu`. -/
theorem rS_weight_integrableOn {lam mu : ℝ} (h : lam < mu) :
    IntegrableOn (fun y : ℝ => rS y ^ (2 * (mu - lam) - 1)) (Ioo (0:ℝ) 4) := by
  have he : -1 < 2 * (mu - lam) - 1 := by linarith
  refine (majorant_integrableOn he).mono' ?_ ?_
  · exact ((rS_contDiff (n := 0)).continuous.measurable.pow_const _).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (rS_pos hy.1 hy.2).le _)]
    exact rS_rpow_le _ hy.1 hy.2

end KWMW385F
