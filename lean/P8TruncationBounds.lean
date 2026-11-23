import P8TruncationDeriv

noncomputable section
namespace KWP8Truncation
open scoped Topology InnerProductSpace

theorem radial_nonneg (L : ℝ) (z : E) : 0 ≤ radial L z := by
  unfold radial
  positivity

theorem radial_weight_bound (L : ℝ) (hL : 0 < L) (z : E) :
    radial L z * ‖z‖^2 ≤ 6 * theta L z := by
  have hq := denom_pos L hL z
  have heq : radial L z * ‖z‖^2 =
      6 * theta L z * (L^6 / (L^6 + (‖z‖^2)^3)) := by
    unfold radial theta
    field_simp
    ring
  rw [heq]
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (theta_nonneg L z))
    ((div_le_one hq).2 (le_add_of_nonneg_right (by positivity)))

theorem dG_coercive (L : ℝ) (z v : E) :
    theta L z * ‖v‖^2 ≤ ⟪v, dG L z v⟫_ℝ := by
  rw [dG_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm v z]
  nlinarith [mul_nonneg (radial_nonneg L z) (sq_nonneg (⟪v, z⟫_ℝ))]

theorem dG_weighted_bound (L : ℝ) (hL : 0 < L) (z v : E) :
    ‖dG L z v‖ ≤ 7 * theta L z * ‖v‖ := by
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
    _ ≤ 7 * theta L z * ‖v‖ := by
      nlinarith [mul_le_mul_of_nonneg_right (radial_weight_bound L hL z) (norm_nonneg v)]

theorem dG_opNorm_bound (L : ℝ) (hL : 0 < L) (z : E) : ‖dG L z‖ ≤ 7 * L^6 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  exact (dG_weighted_bound L hL z v).trans (by gcongr; exact theta_le_cap L hL z)

theorem sqrt_theta (L : ℝ) (hL : 0 < L) (z : E) :
    Real.sqrt (theta L z) = L^3 * ‖z‖^3 / Real.sqrt (L^6 + (‖z‖^2)^3) := by
  apply (Real.sqrt_eq_iff_eq_sq (theta_nonneg L z) (by positivity)).2
  rw [div_pow, Real.sq_sqrt (denom_pos L hL z).le]
  unfold theta
  ring

theorem dH_weighted_bound (L : ℝ) (hL : 0 < L) (z v : E) :
    ‖dH L z v‖ ≤ 4 * Real.sqrt (theta L z) * ‖v‖ := by
  have hq := denom_pos L hL z
  have hs := Real.sqrt_pos.2 hq
  have hsq := Real.sq_sqrt hq.le
  have hc : 0 ≤ L^3 * ‖z‖^2 * (4 * L^6 + (‖z‖^2)^3) /
      Real.sqrt (L^6 + (‖z‖^2)^3)^3 := by positivity
  have hcoef : L^3 * ‖z‖^2 * (4 * L^6 + (‖z‖^2)^3) /
      Real.sqrt (L^6 + (‖z‖^2)^3)^3 * ‖z‖ ≤
      4 * (L^3 * ‖z‖^3 / Real.sqrt (L^6 + (‖z‖^2)^3)) := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc]
    rw [div_le_div_iff₀ (pow_pos hs 3) hs]
    have hn : 0 ≤ 3 * L^3 * ‖z‖^9 * Real.sqrt (L^6 + (‖z‖^2)^3) := by positivity
    have he := congrArg
      (fun q : ℝ => 4 * L^3 * ‖z‖^3 * Real.sqrt (L^6 + (‖z‖^2)^3) * q) hsq
    dsimp only at he
    nlinarith only [hn, he]
  rw [dH_apply, norm_mul, Real.norm_of_nonneg hc]
  calc
    _ ≤ (L^3 * ‖z‖^2 * (4 * L^6 + (‖z‖^2)^3) /
        Real.sqrt (L^6 + (‖z‖^2)^3)^3) * (‖z‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) z v) hc
    _ ≤ 4 * Real.sqrt (theta L z) * ‖v‖ := by
      rw [sqrt_theta L hL z]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef (norm_nonneg v)

theorem dH_opNorm_bound (L : ℝ) (hL : 0 < L) (z : E) : ‖dH L z‖ ≤ 4 * L^3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hs : Real.sqrt (theta L z) ≤ L^3 := by
    calc
      _ ≤ Real.sqrt (L^6) := Real.sqrt_le_sqrt (theta_le_cap L hL z)
      _ = L^3 := by
        rw [show L^6 = (L^3)^2 by ring]
        exact Real.sqrt_sq (by positivity)
  exact (dH_weighted_bound L hL z v).trans (by gcongr)

theorem dH_weighted_sq_bound (L : ℝ) (hL : 0 < L) (z v : E) :
    ‖dH L z v‖^2 ≤ 16 * theta L z * ‖v‖^2 := by
  have hb := pow_le_pow_left₀ (norm_nonneg (dH L z v)) (dH_weighted_bound L hL z v) 2
  have hs := Real.sq_sqrt (theta_nonneg L z)
  calc
    _ ≤ (4 * Real.sqrt (theta L z) * ‖v‖)^2 := hb
    _ = 16 * theta L z * ‖v‖^2 := by rw [mul_pow, mul_pow, hs]; ring

theorem fderiv_G_bound (L : ℝ) (hL : 0 < L) (z : E) :
    ‖fderiv ℝ (G L) z‖ ≤ 7 * L^6 := by rw [fderiv_G L hL z]; exact dG_opNorm_bound L hL z

theorem fderiv_H_bound (L : ℝ) (hL : 0 < L) (z : E) :
    ‖fderiv ℝ (H L) z‖ ≤ 4 * L^3 := by rw [fderiv_H L hL z]; exact dH_opNorm_bound L hL z

end KWP8Truncation
