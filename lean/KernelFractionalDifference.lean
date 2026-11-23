import KernelDifferencePointwise

/-! Global fractional difference bound for the actual eight-by-eight kernel.
Only the already proved pointwise size and derivative bounds are used. -/
set_option autoImplicit false
noncomputable section
namespace KWKernelFractionalDifference
open KWTargetPerturbation KWDiracKernel KWKernelPointwise KWKernelDifferencePointwise

theorem small_separation_interpolation (h r : ℝ) (hh : 0<h) (hr : 0<r)
    (hhr : h≤r) : r^(-4:ℝ)*h≤h^(1/3:ℝ)*r^(-10/3:ℝ) := by
  have hs := Real.rpow_le_rpow hh.le hhr (by norm_num : (0:ℝ)≤2/3)
  have heh : h=h^(1/3:ℝ)*h^(2/3:ℝ) := by
    rw [← Real.rpow_add hh]
    norm_num
  have her : r^(-4:ℝ)*r^(2/3:ℝ)=r^(-10/3:ℝ) := by
    rw [← Real.rpow_add hr]
    norm_num
  calc
    r^(-4:ℝ)*h = (r^(-4:ℝ)*h^(1/3:ℝ))*h^(2/3:ℝ) := by
      conv_lhs => rw [heh]
      ring
    _ ≤ (r^(-4:ℝ)*h^(1/3:ℝ))*r^(2/3:ℝ) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = h^(1/3:ℝ)*r^(-10/3:ℝ) := by rw [← her]; ring

theorem large_separation_interpolation (h r : ℝ) (hh : 0<h) (hr : 0<r)
    (hrh : r≤3*h) : r^(-3:ℝ)≤3*h^(1/3:ℝ)*r^(-10/3:ℝ) := by
  have hp := Real.rpow_le_rpow hr.le hrh (by norm_num : (0:ℝ)≤1/3)
  have hc : (3:ℝ)^(1/3:ℝ)≤3 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3)
        (by norm_num : (1/3:ℝ)≤1)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) hh.le] at hp
  have htop : r^(1/3:ℝ)≤3*h^(1/3:ℝ) :=
    hp.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have he : r^(-3:ℝ)=r^(1/3:ℝ)*r^(-10/3:ℝ) := by
    rw [← Real.rpow_add hr]
    norm_num
  rw [he]
  exact mul_le_mul_of_nonneg_right htop (by positivity)

/-- Uniform in the regularization parameter, for every matrix entry and
every pair off the pole. This is pointwise, before the integral estimate. -/
theorem fractional_kernel_difference (epsilon : ℝ) (x y : Point)
    (hx : x≠0) (hy : y≠0) (r c : Fin 8) :
    |kernel epsilon x r c-kernel epsilon y r c|≤
      1088*‖x-y‖^(1/3:ℝ)*(‖x‖^(-10/3:ℝ)+‖y‖^(-10/3:ℝ)) := by
  by_cases he : x=y
  · subst y
    simp
  have hh : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hxn : 0<‖x‖ := norm_pos_iff.mpr hx
  have hyn : 0<‖y‖ := norm_pos_iff.mpr hy
  by_cases hsmall : ‖x-y‖≤‖x‖/2
  · have h := far_kernel_difference epsilon x y hx hsmall r c
    have hi := small_separation_interpolation ‖x-y‖ ‖x‖ hh hxn (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤1088)
    have hother : 0≤1088*‖x-y‖^(1/3:ℝ)*‖y‖^(-10/3:ℝ) := by positivity
    nlinarith
  · have hxx : ‖x‖≤3*‖x-y‖ := by linarith
    have hyy : ‖y‖≤3*‖x-y‖ := by
      have ht := norm_sub_norm_le y x
      rw [norm_sub_rev] at ht
      linarith
    have hi := large_separation_interpolation ‖x-y‖ ‖x‖ hh hxn hxx
    have hj := large_separation_interpolation ‖x-y‖ ‖y‖ hh hyn hyy
    have hb := (abs_sub (kernel epsilon x r c) (kernel epsilon y r c)).trans
      (add_le_add (kernel_bound epsilon x hx r c) (kernel_bound epsilon y hy r c))
    have hn : 0≤‖x-y‖^(1/3:ℝ)*(‖x‖^(-10/3:ℝ)+‖y‖^(-10/3:ℝ)) := by positivity
    nlinarith

end KWKernelFractionalDifference
