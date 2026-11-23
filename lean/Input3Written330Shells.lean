import Input3NearShells
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel
set_option autoImplicit false
namespace Input3NearVolume

/-- The actual P4 difference comparison from 4δ to 3/64 includes its outer δ. -/
theorem middle_delta (p : Point) (hy : 0 < p 3) (δ : ℝ) (hδ : 0 < δ) (hc : δ ≤ 1/1024) :
    δ * (∫ q, profile p (bandPower (4*δ) (3/64) (-5+1/3)) q ∂sourceMeasure) ≤
      48 * δ ^ (1/3:ℝ) := by
  have H := (middle p hy (4*δ) (3/64) (by positivity) (by linarith) le_rfl).2
  have hpow := Real.rpow_le_rpow_of_nonpos hδ (by linarith : δ ≤ 4*δ) (by norm_num : -(2/3:ℝ) ≤ 0)
  calc
    _ ≤ δ * (48 * (4*δ)^(-(2/3):ℝ)) := mul_le_mul_of_nonneg_left H hδ.le
    _ ≤ 48 * (δ * δ^(-(2/3):ℝ)) := by nlinarith [mul_le_mul_of_nonneg_left hpow hδ.le]
    _ = _ := by
      congr 1
      conv_lhs => lhs; rw [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ]
      norm_num

/-- Any positive scale ε with 5ε inside the near region controls the asymmetric annulus. -/
theorem annulus_three_five (p : Point) (hy : 0 < p 3) (ε : ℝ) (hε : 0 < ε) (hc : 5*ε ≤ 3/64) :
    (∫ q, profile p (bandPower (3*ε) (5*ε) (-4)) q ∂sourceMeasure) < 32 := by
  have H := (annulus p hy (3*ε) (5*ε) (by positivity) (by linarith) hc).2
  have hr : 5*ε/(3*ε) = 5/3 := by field_simp; ring
  rw [hr] at H
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : 0 < (5/3:ℝ))
  linarith

end Input3NearVolume
