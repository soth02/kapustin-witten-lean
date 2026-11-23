import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.LIntegral

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

namespace Input2InvBand578

lemma comparison (e1 e2 b : ℝ) (h1 : 0 < e1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    Set.indicator {b : ℝ | e1 ≤ 1 - b ^ 2 ∧ 1 - b ^ 2 ≤ e2}
      (fun b => ENNReal.ofReal (1 / (1 - b ^ 2))) b ≤
    Set.indicator (Set.Icc (e1 / 2) e2)
      (fun t => ENNReal.ofReal (1 / t)) (1 - b) := by
  by_cases h : e1 ≤ 1 - b ^ 2 ∧ 1 - b ^ 2 ≤ e2
  · have ht : 0 < 1 - b := sub_pos.mpr hb.2
    have hm : 1 - b ≤ 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
    have hu : 1 - b ^ 2 ≤ 2 * (1 - b) := by nlinarith [sq_nonneg (1-b)]
    have hi : 1 - b ∈ Set.Icc (e1/2) e2 := ⟨by linarith [h.1], hm.trans h.2⟩
    rw [Set.indicator_of_mem (show b ∈ {b : ℝ | e1 ≤ 1-b^2 ∧ 1-b^2 ≤ e2} from h),
      Set.indicator_of_mem hi]
    exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le ht hm)
  · rw [Set.indicator_of_not_mem (show b ∉ {b : ℝ | e1 ≤ 1-b^2 ∧ 1-b^2 ≤ e2} from h)]
    exact zero_le _

lemma reciprocal_integral (a c : ℝ) (ha : 0 < a) (hac : a ≤ c) :
    (∫⁻ t in Set.Icc a c, ENNReal.ofReal (1 / t)) =
      ENNReal.ofReal (Real.log (c / a)) := by
  have hc : 0 < c := ha.trans_le hac
  have hcont : ContinuousOn (fun t : ℝ => 1 / t) (Set.Icc a c) :=
    continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (ha.trans_le ht.1))
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hac,
      integral_one_div_of_pos ha hc]
  · exact (ae_restrict_mem measurableSet_Icc).mono (fun t ht => le_of_lt (one_div_pos.mpr (ha.trans_le ht.1)))

theorem inv_band_1d (ε₁ ε₂ : ℝ) (h1 : 0 < ε₁) (h12 : ε₁ ≤ ε₂) (h2 : ε₂ ≤ 1) :
    ∫⁻ b in Set.Ioo (0 : ℝ) 1,
        Set.indicator {b : ℝ | ε₁ ≤ 1 - b ^ 2 ∧ 1 - b ^ 2 ≤ ε₂}
          (fun b => ENNReal.ofReal (1 / (1 - b ^ 2))) b ≤
      ENNReal.ofReal (Real.log (2 * ε₂ / ε₁)) := by
  letI : (volume : Measure ℝ).IsNegInvariant := ⟨by
    change Measure.map (fun x : ℝ => -x) volume = volume
    simpa using (Real.map_volume_mul_left (show (-1 : ℝ) ≠ 0 by norm_num))⟩
  let g : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (ε₁/2) ε₂)
    (fun t => ENNReal.ofReal (1/t))
  calc
    _ ≤ ∫⁻ b in Set.Ioo (0 : ℝ) 1, g (1-b) :=
      setLIntegral_mono' measurableSet_Ioo (fun b hb => comparison ε₁ ε₂ b h1 hb)
    _ ≤ ∫⁻ b : ℝ, g (1-b) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ t : ℝ, g t := lintegral_sub_left_eq_self g 1
    _ = ∫⁻ t in Set.Icc (ε₁/2) ε₂, ENNReal.ofReal (1/t) :=
      lintegral_indicator measurableSet_Icc _
    _ = ENNReal.ofReal (Real.log (ε₂ / (ε₁/2))) :=
      reciprocal_integral _ _ (by linarith) (by linarith)
    _ = _ := by congr 2; field_simp; ring

end Input2InvBand578
