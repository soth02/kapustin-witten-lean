import Input3NearVolume
import Mathlib.Analysis.SpecialFunctions.Integrals
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel
set_option autoImplicit false
namespace Input3NearVolume

noncomputable def bandPower (a b e t : ℝ) := (Ioc a b).indicator (fun u : ℝ => u^e) t

private theorem weighted (a b e : ℝ) (ha : 0 ≤ a) :
    (∫ t in Ioi (0:ℝ), t^3 * bandPower a b e t) = ∫ t in Ioc a b, t^(3+e) := by
  have he (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : t^3 * bandPower a b e t =
      (Ioc a b).indicator (fun v : ℝ => v^(3+e)) t := by
    by_cases h : t ∈ Ioc a b
    · simp only [bandPower,indicator_of_mem h]
      rw [← Real.rpow_natCast,← Real.rpow_add ht]
      norm_num
    · simp [bandPower,indicator_of_not_mem h]
  rw [setIntegral_congr_fun measurableSet_Ioi he,setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (show Ioc a b ⊆ Ioi 0 from fun _ ht => lt_of_le_of_lt ha ht.1)]

private theorem band (p : Point) (hy : 0 < p 3) (a b e : ℝ) (ha : 0 ≤ a) (hb : b ≤ 3/64)
    {v : ℝ} (hv : 0 < v) (h : (∫ t in Ioc a b, t^(3+e)) = v) :
    Integrable (profile p (bandPower a b e)) sourceMeasure ∧
    (∫ q, profile p (bandPower a b e) q ∂sourceMeasure) ≤ 32*v := by
  have H := (weighted a b e ha).trans h
  rw [← H]
  apply uniform p hy
  · exact (measurable_id.pow measurable_const).indicator measurableSet_Ioc
  · intro t
    by_cases ht : t ∈ Ioc a b
    · simpa only [bandPower,indicator_of_mem ht] using Real.rpow_nonneg (ha.trans ht.1.le) e
    · simp [bandPower,indicator_of_not_mem ht]
  · intro t ht
    exact indicator_of_not_mem (show t ∉ Ioc a b from fun h => (not_lt.mpr (h.2.trans hb)) ht) _
  · apply Integrable.of_integral_ne_zero
    rw [polar,H]
    exact (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hv).ne'

/-- Written 330 near value and the ball removed at each close output. -/
theorem near (p : Point) (hy : 0 < p 3) (R : ℝ) (hR : 0 < R) (hcap : R ≤ 3/64) :
    Integrable (profile p (bandPower 0 R (-4+1/3))) sourceMeasure ∧
    (∫ q, profile p (bandPower 0 R (-4+1/3)) q ∂sourceMeasure) ≤ 96 * R^(1/3:ℝ) := by
  have he : (∫ t in Ioc 0 R, t^(3+(-4+1/3):ℝ)) = 3*R^(1/3:ℝ) := by
    rw [← intervalIntegral.integral_of_le hR.le,integral_rpow (Or.inl (by norm_num))]
    norm_num
    ring
  obtain ⟨hi,hv⟩ := band p hy 0 R (-4+1/3) le_rfl hcap (mul_pos (by norm_num) (Real.rpow_pos_of_pos hR _)) he
  exact ⟨hi,by linarith⟩

/-- Off the ball of radius a, the derivative comparison costs at most 48 a^(-2/3). -/
theorem middle (p : Point) (hy : 0 < p 3) (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 3/64) :
    Integrable (profile p (bandPower a b (-5+1/3))) sourceMeasure ∧
    (∫ q, profile p (bandPower a b (-5+1/3)) q ∂sourceMeasure) ≤ 48 * a^(-(2/3):ℝ) := by
  have he : (∫ t in Ioc a b, t^(3+(-5+1/3):ℝ)) =
      (3/2)*(a^(-(2/3):ℝ)-b^(-(2/3):ℝ)) := by
    rw [← intervalIntegral.integral_of_le hab.le,integral_rpow (Or.inr ⟨by norm_num,?_⟩)]
    · norm_num
      ring
    · rw [uIcc_of_le hab.le]
      exact fun h => (not_le.mpr ha) h.1
  have hdiv := Real.rpow_lt_rpow_of_neg ha hab (by norm_num : -(2/3:ℝ)<0)
  obtain ⟨hi,hv⟩ := band p hy a b (-5+1/3) ha.le hb (mul_pos (by norm_num) (sub_pos.mpr hdiv)) he
  exact ⟨hi,by linarith [Real.rpow_pos_of_pos (ha.trans hab) (-(2/3):ℝ)]⟩

/-- Absolute shell mass for the symmetric difference of two truncations. -/
theorem annulus (p : Point) (hy : 0 < p 3) (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 3/64) :
    Integrable (profile p (bandPower a b (-4))) sourceMeasure ∧
    (∫ q, profile p (bandPower a b (-4)) q ∂sourceMeasure) ≤ 32 * Real.log (b/a) := by
  apply band p hy a b (-4) ha.le hb (Real.log_pos ((one_lt_div ha).mpr hab))
  norm_num only [show (3+ -4:ℝ) = -1 by norm_num,Real.rpow_neg_one]
  rw [← intervalIntegral.integral_of_le hab.le,integral_inv_of_pos ha (ha.trans hab)]

end Input3NearVolume
