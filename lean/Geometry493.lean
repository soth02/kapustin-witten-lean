import P3493
set_option autoImplicit false
noncomputable section
namespace KWP3493
open KWP7Ball459 KWA3StaticSlices KWEnergyStepC3S7Lean246

theorem norm_rad (q : Space) : ‖q‖ = rad (spatial q) := by
  simp [EuclideanSpace.norm_eq, rad, spatial, Fin.sum_univ_succ,
    Real.norm_eq_abs, sq_abs, add_assoc]

theorem center_spatial (z : SpatialPoint) : spatial (center z) = z := rfl

theorem ball_geometry (z : SpatialPoint) (hy : 0 < z 2) (q : Space)
    (hq : q ∈ Metric.closedBall (center z) (z 2 / 4)) :
    3 * z 2 / 4 ≤ q 2 ∧ 3 * rad z / 4 ≤ rad (spatial q) := by
  have hd : ‖q - center z‖ ≤ z 2 / 4 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hq
  have hc : |q 2 - z 2| ≤ z 2 / 4 := by
    have h := PiLp.norm_apply_le (q - center z) (2 : Fin 3)
    have hh : |q 2 - z 2| ≤ ‖q - center z‖ := by simpa [center, Real.norm_eq_abs] using h
    exact hh.trans hd
  have hyR : z 2 ≤ rad z := by
    have h := PiLp.norm_apply_le (center z) (2 : Fin 3)
    rw [norm_rad, center_spatial] at h
    simpa [center, Real.norm_eq_abs, abs_of_pos hy] using h
  have hn : ‖center z‖ ≤ ‖q‖ + ‖q - center z‖ := by
    have h := norm_add_le q (center z - q)
    simpa only [add_sub_cancel, norm_sub_rev] using h
  rw [norm_rad, center_spatial, norm_rad] at hn
  constructor
  · linarith [(abs_le.mp hc).1]
  · linarith

theorem constants_finish (X Y G : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : G ≤ 12 * ((4 / 3) * X) + (10 / 9) * (8 * X + 16 * Y)) :
    G ≤ 25 * X + 18 * Y := by linarith

end KWP3493
