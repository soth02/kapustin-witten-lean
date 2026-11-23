import A3HeightBallWeight

noncomputable section
namespace KWA3HeightWeightAbsorption
open KWTargetEnergy

/-- The actual bounded target weight is at most one for nonnegative exponent. -/
theorem weight_le_one (nu h : ℝ) (hnu : 0 ≤ nu) (hh : 0 < h) :
    weight nu h ≤ 1 := by
  apply Real.rpow_le_one (by positivity)
  · exact (div_le_one (by linarith)).mpr (by linarith)
  · exact hnu

/-- On a finite height interval, the rescaled O(amplitude * h) source is
dominated by the same weight as the critical L4 input. No scalar PDE is used. -/
theorem height_le_weight (nu h H : ℝ) (hnu : nu ≤ 1) (hh : 0 < h)
    (hhH : h ≤ H) : h ≤ (1+H) * weight nu h := by
  have hp : 0 < h/(1+h) := div_pos hh (by linarith)
  have hp1 : h/(1+h) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hr : h/(1+h) ≤ weight nu h := by
    simpa only [Real.rpow_one,weight] using
      (Real.rpow_le_rpow_of_exponent_ge hp hp1 hnu)
  have hw : 0 ≤ weight nu h := Real.rpow_nonneg hp.le _
  calc
    h = (1+h)*(h/(1+h)) := by field_simp
    _ ≤ (1+h)*weight nu h := mul_le_mul_of_nonneg_left hr (by linarith)
    _ ≤ (1+H)*weight nu h := mul_le_mul_of_nonneg_right (by linarith) hw

/-- Arithmetic in the quantitative C0 bootstrap, retaining the quadratic
term. Small amplitude and the bounded weight give a linear weighted output. -/
theorem quadratic_estimate_absorption (nu h amplitude K A C : ℝ)
    (hnu : 0 ≤ nu) (hh : 0 < h) (ha : 0 ≤ amplitude) (ha1 : amplitude ≤ 1)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hbound : A ≤ K * amplitude * weight nu h) :
    C * (A + A^2) ≤ C * (K+K^2) * amplitude * weight nu h := by
  have hw : 0 ≤ weight nu h := Real.rpow_nonneg (by positivity) _
  have hw1 := weight_le_one nu h hnu hh
  have hz : 0 ≤ amplitude * weight nu h := mul_nonneg ha hw
  have hz1 : amplitude * weight nu h ≤ 1 := by nlinarith
  have hz2 : (amplitude * weight nu h)^2 ≤ amplitude * weight nu h := by nlinarith
  have hkz : 0 ≤ K * (amplitude * weight nu h) := mul_nonneg hK hz
  have hA2 : A^2 ≤ K^2 * (amplitude * weight nu h)^2 := by nlinarith
  have hb2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg K)
  have hb : A + A^2 ≤ (K+K^2)*amplitude*weight nu h := by nlinarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb hC

end KWA3HeightWeightAbsorption
