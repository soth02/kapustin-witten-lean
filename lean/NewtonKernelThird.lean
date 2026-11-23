import NewtonKernelBounds

/-! One further actual derivative controls the fixed cutoff annulus.
No fourth-order kernel estimate or supplied derivative field is used. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonKernel
open KWA3ScalarRescaleDefs (spatialDeriv hessian)
open Filter
open scoped Topology

theorem hessian_slice_derivative (epsilon : ℝ) (x : Spatial)
    (hq : 0 < denominator epsilon x) (i j k : Fin 3) :
    HasDerivAt (fun t => hessian (newton epsilon) (Function.update x k t) i j)
      (-15*x i*x j*x k*denominator epsilon x^(-7/2 : ℝ) +
        3*((if i=k then 1 else 0)*x j+(if j=k then 1 else 0)*x i+
          (if i=j then 1 else 0)*x k)*denominator epsilon x^(-5/2 : ℝ)) (x k) := by
  have hpos : 0 < denominator epsilon (Function.update x k (x k)) := by simpa
  have hd5 := denominator_power_derivative epsilon x k (x k) (-5/2) hpos
  have hd3 := denominator_power_derivative epsilon x k (x k) (-3/2) hpos
  simp only [Function.update_eq_self] at hd5 hd3
  have hc : Continuous (fun t => denominator epsilon (Function.update x k t)) := by
    simp only [denominator,spatialSquare_update]
    fun_prop
  have he : (fun t => hessian (newton epsilon) (Function.update x k t) i j) =ᶠ[𝓝 (x k)]
      (fun t => 3*(Function.update x k t i)*(Function.update x k t j)*
        denominator epsilon (Function.update x k t)^(-5/2 : ℝ) -
        (if i=j then 1 else 0)*denominator epsilon (Function.update x k t)^(-3/2 : ℝ)) := by
    have hp := (isOpen_lt continuous_const hc).mem_nhds hpos
    filter_upwards [hp] with t ht
    exact actual_hessian epsilon _ ht i j
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have hh := (((coordinate_slice_derivative x i k).const_mul 3).mul
    (coordinate_slice_derivative x j k)).mul hd5 |>.sub (hd3.const_mul (if i=j then 1 else 0))
  convert hh using 1
  simp only [Function.update_eq_self]
  norm_num
  split_ifs <;> ring

theorem actual_third (epsilon : ℝ) (x : Spatial)
    (hq : 0 < denominator epsilon x) (i j k : Fin 3) :
    spatialDeriv (fun z => hessian (newton epsilon) z i j) x k =
      -15*x i*x j*x k*denominator epsilon x^(-7/2 : ℝ) +
        3*((if i=k then 1 else 0)*x j+(if j=k then 1 else 0)*x i+
          (if i=j then 1 else 0)*x k)*denominator epsilon x^(-5/2 : ℝ) :=
  (hessian_slice_derivative epsilon x hq i j k).deriv

theorem actual_third_bound (epsilon : ℝ) (x : Spatial) (hx : x ≠ 0) (i j k : Fin 3) :
    |spatialDeriv (fun z => hessian (newton epsilon) z i j) x k| ≤
      24*‖x‖^(-4 : ℝ) := by
  have hq := denominator_pos_off_origin epsilon x hx
  have hb7 : denominator epsilon x^(-7/2 : ℝ) ≤ ‖x‖^(-7 : ℝ) := by
    convert denominator_rpow_bound epsilon x hx (-7/2) (by norm_num) using 1
    norm_num
  have hb5 : denominator epsilon x^(-5/2 : ℝ) ≤ ‖x‖^(-5 : ℝ) := by
    convert denominator_rpow_bound epsilon x hx (-5/2) (by norm_num) using 1
    norm_num
  have hp : |-15*x i*x j*x k| ≤ 15*‖x‖^3 := by
    have hij := mul_le_mul (show |x i|≤‖x‖ from norm_le_pi_norm x i)
      (show |x j|≤‖x‖ from norm_le_pi_norm x j) (abs_nonneg _) (norm_nonneg x)
    have hijk := mul_le_mul hij (show |x k|≤‖x‖ from norm_le_pi_norm x k)
      (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [abs_mul,abs_mul,abs_mul]
    norm_num
    nlinarith
  have hdelta (a b c : Fin 3) : |(if a=b then 1 else 0)*x c| ≤ ‖x‖ := by
    split_ifs
    · simpa only [one_mul] using (show |x c|≤‖x‖ from norm_le_pi_norm x c)
    · simpa only [zero_mul,abs_zero] using norm_nonneg x
  have hs : |3*((if i=k then 1 else 0)*x j+(if j=k then 1 else 0)*x i+
      (if i=j then 1 else 0)*x k)| ≤ 9*‖x‖ := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    have hab := abs_add ((if i=k then 1 else 0)*x j) ((if j=k then 1 else 0)*x i)
    have habc := abs_add ((if i=k then 1 else 0)*x j+(if j=k then 1 else 0)*x i)
      ((if i=j then 1 else 0)*x k)
    linarith [hdelta i k j,hdelta j k i,hdelta i j k]
  have hfirst : |-15*x i*x j*x k*denominator epsilon x^(-7/2 : ℝ)| ≤
      15*‖x‖^(-4 : ℝ) := by
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hq.le _)]
    calc
      _ ≤ (15*‖x‖^3)*‖x‖^(-7 : ℝ) :=
        mul_le_mul hp hb7 (Real.rpow_nonneg hq.le _) (by positivity)
      _ = 15*(‖x‖^3*‖x‖^(-7 : ℝ)) := by ring
      _ = _ := by rw [norm_power_join x hx 3 (-7)]; norm_num
  have hsecond : |3*((if i=k then 1 else 0)*x j+(if j=k then 1 else 0)*x i+
      (if i=j then 1 else 0)*x k)*denominator epsilon x^(-5/2 : ℝ)| ≤
      9*‖x‖^(-4 : ℝ) := by
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hq.le _)]
    calc
      _ ≤ (9*‖x‖)*‖x‖^(-5 : ℝ) :=
        mul_le_mul hs hb5 (Real.rpow_nonneg hq.le _) (by positivity)
      _ = 9*(‖x‖^1*‖x‖^(-5 : ℝ)) := by ring
      _ = _ := by rw [norm_power_join x hx 1 (-5)]; norm_num
  rw [actual_third epsilon x hq]
  exact (abs_add _ _).trans (by linarith)

end KWNewtonKernel
