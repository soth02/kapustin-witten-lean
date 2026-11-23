import NewtonKernelDerivatives

/-! Pointwise Newton bounds uniform in the real regularization parameter.
The norm is the original coordinate norm on Fin 3, never a changed measure. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonKernel
open KWA3ScalarRescaleDefs (spatialDeriv hessian)

theorem denominator_rpow_bound (epsilon : ℝ) (x : Spatial) (hx : x ≠ 0)
    (power : ℝ) (hp : power ≤ 0) :
    denominator epsilon x^power ≤ ‖x‖^(2*power) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb : ‖x‖^2 ≤ denominator epsilon x := by
    unfold denominator
    linarith [coordinate_norm_sq_le_sum x,sq_nonneg epsilon]
  have he := Real.rpow_le_rpow_of_nonpos (pow_pos hn 2) hb hp
  simpa only [← Real.rpow_natCast_mul hn.le 2 power] using he

theorem norm_power_join (x : Spatial) (hx : x ≠ 0) (n : ℕ) (power : ℝ) :
    ‖x‖^n*‖x‖^power = ‖x‖^((n : ℝ)+power) := by
  rw [← Real.rpow_natCast,← Real.rpow_add (norm_pos_iff.mpr hx)]

theorem newton_bound (epsilon : ℝ) (x : Spatial) (hx : x ≠ 0) :
    |newton epsilon x| ≤ ‖x‖^(-1 : ℝ) := by
  rw [newton,abs_of_nonneg (Real.rpow_nonneg (denominator_nonneg epsilon x) _)]
  convert denominator_rpow_bound epsilon x hx (-1/2) (by norm_num) using 1
  norm_num

theorem actual_gradient_bound (epsilon : ℝ) (x : Spatial) (hx : x ≠ 0) (i : Fin 3) :
    |spatialDeriv (newton epsilon) x i| ≤ ‖x‖^(-2 : ℝ) := by
  have hq := denominator_pos_off_origin epsilon x hx
  have hb : denominator epsilon x^(-3/2 : ℝ) ≤ ‖x‖^(-3 : ℝ) := by
    convert denominator_rpow_bound epsilon x hx (-3/2) (by norm_num) using 1
    norm_num
  rw [actual_gradient epsilon x hq i,abs_mul,abs_neg,
    abs_of_nonneg (Real.rpow_nonneg hq.le _)]
  calc
    _ ≤ ‖x‖*‖x‖^(-3 : ℝ) :=
      mul_le_mul (show |x i|≤‖x‖ from norm_le_pi_norm x i) hb
        (Real.rpow_nonneg hq.le _) (norm_nonneg _)
    _ = _ := by
      have hh := norm_power_join x hx 1 (-3)
      norm_num at hh
      exact hh

/-- Every entry of the actual Hessian has a common inverse-cube majorant,
uniformly including the zero regularization parameter away from the origin. -/
theorem actual_hessian_bound (epsilon : ℝ) (x : Spatial) (hx : x ≠ 0) (i j : Fin 3) :
    |hessian (newton epsilon) x i j| ≤ 4*‖x‖^(-3 : ℝ) := by
  have hq := denominator_pos_off_origin epsilon x hx
  have hb5 : denominator epsilon x^(-5/2 : ℝ) ≤ ‖x‖^(-5 : ℝ) := by
    convert denominator_rpow_bound epsilon x hx (-5/2) (by norm_num) using 1
    norm_num
  have hb3 : denominator epsilon x^(-3/2 : ℝ) ≤ ‖x‖^(-3 : ℝ) := by
    convert denominator_rpow_bound epsilon x hx (-3/2) (by norm_num) using 1
    norm_num
  have hp : |3*x i*x j| ≤ 3*‖x‖^2 := by
    have hmul := mul_le_mul (show |x i|≤‖x‖ from norm_le_pi_norm x i)
      (show |x j|≤‖x‖ from norm_le_pi_norm x j) (abs_nonneg _) (norm_nonneg x)
    rw [abs_mul,abs_mul]
    norm_num
    nlinarith
  have hfirst : |3*x i*x j*denominator epsilon x^(-5/2 : ℝ)| ≤ 3*‖x‖^(-3 : ℝ) := by
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hq.le _)]
    calc
      _ ≤ (3*‖x‖^2)*‖x‖^(-5 : ℝ) :=
        mul_le_mul hp hb5 (Real.rpow_nonneg hq.le _) (by positivity)
      _ = 3*(‖x‖^2*‖x‖^(-5 : ℝ)) := by ring
      _ = _ := by rw [norm_power_join x hx 2 (-5)]; norm_num
  have hsecond : |(if i=j then 1 else 0)*denominator epsilon x^(-3/2 : ℝ)| ≤
      ‖x‖^(-3 : ℝ) := by
    split_ifs
    · simpa only [one_mul,abs_of_nonneg (Real.rpow_nonneg hq.le _)] using hb3
    · simp only [zero_mul,abs_zero]
      exact Real.rpow_nonneg (norm_nonneg _) _
  rw [actual_hessian epsilon x hq i j]
  exact (abs_sub _ _).trans (by linarith)

end KWNewtonKernel
