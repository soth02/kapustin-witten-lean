import NewtonKernelLaplacian

/-! Exact positive dilation laws for the kernel and its actual derivatives. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonKernel
open KWA3ScalarRescaleDefs (spatialDeriv hessian)

theorem denominator_dilate (a epsilon : ℝ) (x : Spatial) :
    denominator (a*epsilon) (a • x)=a^2*denominator epsilon x := by
  simp only [denominator,spatialSquare,Pi.smul_apply,smul_eq_mul,mul_pow,
    Finset.mul_sum,mul_add]

theorem denominator_power_dilate (a epsilon : ℝ) (ha : 0 < a)
    (x : Spatial) (power : ℝ) :
    denominator (a*epsilon) (a • x)^power = a^(2*power)*denominator epsilon x^power := by
  rw [denominator_dilate,Real.mul_rpow (sq_nonneg _) (denominator_nonneg epsilon x),
    ← Real.rpow_natCast_mul ha.le 2 power]
  norm_num

theorem newton_dilate (a epsilon : ℝ) (ha : 0 < a) (x : Spatial) :
    newton (a*epsilon) (a • x)=a^(-1 : ℝ)*newton epsilon x := by
  unfold newton
  convert denominator_power_dilate a epsilon ha x (-1/2) using 1
  norm_num

theorem actual_gradient_dilate (a epsilon : ℝ) (ha : 0 < a)
    (x : Spatial) (hq : 0 < denominator epsilon x) (i : Fin 3) :
    spatialDeriv (newton (a*epsilon)) (a • x) i =
      a^(-2 : ℝ)*spatialDeriv (newton epsilon) x i := by
  have hqa : 0 < denominator (a*epsilon) (a • x) := by
    rw [denominator_dilate]
    exact mul_pos (sq_pos_of_pos ha) hq
  have hs : a*a^(-3 : ℝ)=a^(-2 : ℝ) := by
    have hh := power_shift a ha (-3)
    norm_num at hh
    exact hh
  have hp : denominator (a*epsilon) (a • x)^(-3/2 : ℝ) =
      a^(-3 : ℝ)*denominator epsilon x^(-3/2 : ℝ) := by
    convert denominator_power_dilate a epsilon ha x (-3/2) using 1
    norm_num
  rw [actual_gradient _ _ hqa,actual_gradient _ _ hq,hp]
  simp only [Pi.smul_apply,smul_eq_mul]
  calc
    _ = -(a*a^(-3 : ℝ))*x i*denominator epsilon x^(-3/2 : ℝ) := by ring
    _ = _ := by rw [hs]; ring

theorem actual_hessian_dilate (a epsilon : ℝ) (ha : 0 < a)
    (x : Spatial) (hq : 0 < denominator epsilon x) (i j : Fin 3) :
    hessian (newton (a*epsilon)) (a • x) i j =
      a^(-3 : ℝ)*hessian (newton epsilon) x i j := by
  have hqa : 0 < denominator (a*epsilon) (a • x) := by
    rw [denominator_dilate]
    exact mul_pos (sq_pos_of_pos ha) hq
  have hs : a^2*a^(-5 : ℝ)=a^(-3 : ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_add ha]
    norm_num
  have hp5 : denominator (a*epsilon) (a • x)^(-5/2 : ℝ) =
      a^(-5 : ℝ)*denominator epsilon x^(-5/2 : ℝ) := by
    convert denominator_power_dilate a epsilon ha x (-5/2) using 1
    norm_num
  have hp3 : denominator (a*epsilon) (a • x)^(-3/2 : ℝ) =
      a^(-3 : ℝ)*denominator epsilon x^(-3/2 : ℝ) := by
    convert denominator_power_dilate a epsilon ha x (-3/2) using 1
    norm_num
  rw [actual_hessian _ _ hqa,actual_hessian _ _ hq,hp5,hp3]
  simp only [Pi.smul_apply,smul_eq_mul]
  calc
    _ = (a^2*a^(-5 : ℝ))*(3*x i*x j*denominator epsilon x^(-5/2 : ℝ)) -
        a^(-3 : ℝ)*((if i=j then 1 else 0)*denominator epsilon x^(-3/2 : ℝ)) := by ring
    _ = _ := by rw [hs]; ring

end KWNewtonKernel
