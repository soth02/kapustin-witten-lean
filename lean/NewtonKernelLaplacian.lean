import NewtonKernelDerivatives

/-! The exact regularized Newton equation and its zero-parameter harmonic limit. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonKernel
open KWA3ScalarRescaleDefs (spatialDeriv hessian laplacian)

theorem power_shift (q : ℝ) (hq : 0 < q) (power : ℝ) :
    q*q^power = q^(1+power) := by
  nth_rw 1 [← Real.rpow_one q]
  rw [← Real.rpow_add hq]

theorem actual_laplacian (epsilon : ℝ) (x : Spatial)
    (hq : 0 < denominator epsilon x) :
    laplacian (newton epsilon) x =
      -3*epsilon^2*denominator epsilon x^(-5/2 : ℝ) := by
  have hs : denominator epsilon x*denominator epsilon x^(-5/2 : ℝ) =
      denominator epsilon x^(-3/2 : ℝ) := by
    convert power_shift (denominator epsilon x) hq (-5/2) using 1
    norm_num
  unfold laplacian
  rw [actual_hessian epsilon x hq,actual_hessian epsilon x hq,actual_hessian epsilon x hq]
  simp only [if_true,one_mul]
  have hden : denominator epsilon x=epsilon^2+(x 0)^2+(x 1)^2+(x 2)^2 := by
    simp [denominator,spatialSquare,Fin.sum_univ_succ]
    ring
  nth_rw 1 [hden] at hs
  linear_combination 3*hs

theorem regularized_laplacian (epsilon : ℝ) (he : epsilon ≠ 0) (x : Spatial) :
    laplacian (newton epsilon) x =
      -3*epsilon^2*denominator epsilon x^(-5/2 : ℝ) :=
  actual_laplacian epsilon x (denominator_pos_regularized epsilon he x)

theorem harmonic_off_origin (x : Spatial) (hx : x ≠ 0) :
    laplacian (newton 0) x=0 := by
  rw [actual_laplacian 0 x (denominator_pos_off_origin 0 x hx)]
  simp

theorem hessian_trace_zero (x : Spatial) (hx : x ≠ 0) :
    hessian (newton 0) x 0 0+hessian (newton 0) x 1 1+
      hessian (newton 0) x 2 2=0 :=
  harmonic_off_origin x hx

theorem hessian_symmetric (epsilon : ℝ) (x : Spatial)
    (hq : 0 < denominator epsilon x) (i j : Fin 3) :
    hessian (newton epsilon) x i j=hessian (newton epsilon) x j i := by
  rw [actual_hessian epsilon x hq,actual_hessian epsilon x hq]
  by_cases hij : i=j
  · simp [hij]
  · simp only [if_neg hij,if_neg (Ne.symm hij)]
    ring

end KWNewtonKernel
