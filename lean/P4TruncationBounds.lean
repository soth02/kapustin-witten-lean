import P4TruncationDeriv

noncomputable section
namespace KWP4Truncation
open scoped Topology InnerProductSpace

theorem radial_nonneg (L : ℝ) (z : E) : 0 ≤ radial L z := by
  unfold radial
  positivity

theorem radial_weight_bound (L : ℝ) (hL : 0 < L) (z : E) :
    radial L z * ‖z‖^2 ≤ 2 * theta L z := by
  have hq := denom_pos L hL z
  have heq : radial L z * ‖z‖^2 =
      2 * theta L z * (L^2 / (L^2 + ‖z‖^2)) := by
    unfold radial theta
    field_simp
    ring
  rw [heq]
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (theta_nonneg L z))
    ((div_le_one hq).2 (le_add_of_nonneg_right (sq_nonneg _)))

/-- Monotonicity retains the untruncated weight, not merely nonnegativity. -/
theorem dG_coercive (L : ℝ) (z v : E) :
    theta L z * ‖v‖^2 ≤ ⟪v, dG L z v⟫_ℝ := by
  rw [dG_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm v z]
  nlinarith [mul_nonneg (radial_nonneg L z) (sq_nonneg (⟪v, z⟫_ℝ))]

theorem dG_weighted_bound (L : ℝ) (hL : 0 < L) (z v : E) :
    ‖dG L z v‖ ≤ 3 * theta L z * ‖v‖ := by
  calc
    ‖dG L z v‖ ≤ ‖theta L z • v‖ + ‖(radial L z * ⟪z, v⟫_ℝ) • z‖ := by
      rw [dG_apply]
      exact norm_add_le _ _
    _ = theta L z * ‖v‖ + radial L z * ‖⟪z, v⟫_ℝ‖ * ‖z‖ := by
      simp [norm_smul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (theta_nonneg L z),
        abs_of_nonneg (radial_nonneg L z)]
    _ ≤ theta L z * ‖v‖ + radial L z * (‖z‖ * ‖v‖) * ‖z‖ := by
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) z v)
          (radial_nonneg L z)) (norm_nonneg z)) _
    _ = (theta L z + radial L z * ‖z‖^2) * ‖v‖ := by ring
    _ ≤ 3 * theta L z * ‖v‖ := by
      nlinarith [mul_le_mul_of_nonneg_right (radial_weight_bound L hL z) (norm_nonneg v)]

theorem dG_opNorm_bound (L : ℝ) (hL : 0 < L) (z : E) : ‖dG L z‖ ≤ 3 * L^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  exact (dG_weighted_bound L hL z v).trans (by gcongr; exact theta_le_cap L hL z)

theorem sqrt_theta (L : ℝ) (hL : 0 < L) (z : E) :
    Real.sqrt (theta L z) = L * ‖z‖ / Real.sqrt (L^2 + ‖z‖^2) := by
  simp [theta, Real.sqrt_div (mul_nonneg (sq_nonneg L) (sq_nonneg ‖z‖)),
    Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le, Real.sqrt_sq (norm_nonneg z)]

theorem dH_weighted_bound (L : ℝ) (hL : 0 < L) (z v : E) :
    ‖dH L z v‖ ≤ 2 * Real.sqrt (theta L z) * ‖v‖ := by
  have hq := denom_pos L hL z
  have hs := Real.sqrt_pos.2 hq
  have hsq := Real.sq_sqrt hq.le
  have hc : 0 ≤ L * (2 * L^2 + ‖z‖^2) / Real.sqrt (L^2 + ‖z‖^2)^3 := by positivity
  have hcoef : L * (2 * L^2 + ‖z‖^2) / Real.sqrt (L^2 + ‖z‖^2)^3 * ‖z‖ ≤
      2 * (L * ‖z‖ / Real.sqrt (L^2 + ‖z‖^2)) := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc]
    rw [div_le_div_iff₀ (pow_pos hs 3) hs]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hL.le (norm_nonneg z)) hs.le)
      (sq_nonneg ‖z‖),
      congrArg (fun q : ℝ => 2 * L * ‖z‖ * Real.sqrt (L^2 + ‖z‖^2) * q) hsq]
  rw [dH_apply, norm_mul, Real.norm_of_nonneg hc]
  calc
    _ ≤ (L * (2 * L^2 + ‖z‖^2) / Real.sqrt (L^2 + ‖z‖^2)^3) * (‖z‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) z v) hc
    _ ≤ 2 * Real.sqrt (theta L z) * ‖v‖ := by
      rw [sqrt_theta L hL z]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef (norm_nonneg v)

theorem dH_opNorm_bound (L : ℝ) (hL : 0 < L) (z : E) : ‖dH L z‖ ≤ 2 * L := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hs : Real.sqrt (theta L z) ≤ L := by
    calc
      _ ≤ Real.sqrt (L^2) := Real.sqrt_le_sqrt (theta_le_cap L hL z)
      _ = L := Real.sqrt_sq hL.le
  exact (dH_weighted_bound L hL z v).trans (by gcongr)

theorem dH_weighted_sq_bound (L : ℝ) (hL : 0 < L) (z v : E) :
    ‖dH L z v‖^2 ≤ 4 * theta L z * ‖v‖^2 := by
  have hb := pow_le_pow_left₀ (norm_nonneg (dH L z v)) (dH_weighted_bound L hL z v) 2
  have hs := Real.sq_sqrt (theta_nonneg L z)
  calc
    _ ≤ (2 * Real.sqrt (theta L z) * ‖v‖)^2 := hb
    _ = 4 * theta L z * ‖v‖^2 := by rw [mul_pow, mul_pow, hs]; ring

theorem fderiv_G_bound (L : ℝ) (hL : 0 < L) (z : E) :
    ‖fderiv ℝ (G L) z‖ ≤ 3 * L^2 := by rw [fderiv_G L hL z]; exact dG_opNorm_bound L hL z

theorem fderiv_H_bound (L : ℝ) (hL : 0 < L) (z : E) :
    ‖fderiv ℝ (H L) z‖ ≤ 2 * L := by rw [fderiv_H L hL z]; exact dH_opNorm_bound L hL z

end KWP4Truncation
