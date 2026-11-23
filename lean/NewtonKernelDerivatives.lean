import NewtonKernelDefs

/-! Actual derivatives of the regularized three-dimensional Newton kernel.
Every formula uses the frozen coordinate-slice derivative, not supplied jets. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonKernel
open KWA3ScalarRescaleDefs (spatialDeriv hessian laplacian)
open Filter
open scoped Topology

theorem denominator_update_derivative (epsilon : ℝ) (x : Spatial)
    (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun u => denominator epsilon (Function.update x i u)) (2*t) t := by
  have he : (fun u => denominator epsilon (Function.update x i u)) =
      (fun u => epsilon^2+(u^2+spatialSquare x-(x i)^2)) := by
    funext u
    simp only [denominator,spatialSquare_update]
  rw [he]
  convert (((hasDerivAt_id t).pow 2).add_const (spatialSquare x)).sub_const
    ((x i)^2) |>.const_add (epsilon^2) using 1
  simp

theorem denominator_power_derivative (epsilon : ℝ) (x : Spatial)
    (i : Fin 3) (t power : ℝ)
    (hq : 0 < denominator epsilon (Function.update x i t)) :
    HasDerivAt (fun u => denominator epsilon (Function.update x i u)^power)
      (power*denominator epsilon (Function.update x i t)^(power-1)*(2*t)) t := by
  convert (denominator_update_derivative epsilon x i t).rpow_const
    (p := power) (Or.inl hq.ne') using 1
  ring

theorem newton_slice_derivative (epsilon : ℝ) (x : Spatial)
    (i : Fin 3) (hq : 0 < denominator epsilon x) :
    HasDerivAt (fun t => newton epsilon (Function.update x i t))
      (-x i*denominator epsilon x^(-3/2 : ℝ)) (x i) := by
  have hpos : 0 < denominator epsilon (Function.update x i (x i)) := by simpa
  have hd := denominator_power_derivative epsilon x i (x i) (-1/2) hpos
  simp only [Function.update_eq_self] at hd
  convert hd using 1
  norm_num [newton]
  ring

theorem actual_gradient (epsilon : ℝ) (x : Spatial)
    (hq : 0 < denominator epsilon x) (i : Fin 3) :
    spatialDeriv (newton epsilon) x i =
      -x i*denominator epsilon x^(-3/2 : ℝ) :=
  (newton_slice_derivative epsilon x i hq).deriv

theorem partiali_formula (epsilon : ℝ) (x : Spatial)
    (hq : 0 < denominator epsilon x) (i : Fin 3) :
    partiali epsilon x i = -x i*denominator epsilon x^(-3/2 : ℝ) :=
  actual_gradient epsilon x hq i

theorem coordinate_slice_derivative (x : Spatial) (i j : Fin 3) :
    HasDerivAt (fun t => Function.update x j t i) (if i=j then 1 else 0) (x j) := by
  by_cases hij : i=j
  · subst i
    simpa only [Function.update_self,if_true] using hasDerivAt_id (x j)
  · simpa only [Function.update_of_ne hij,if_neg hij] using hasDerivAt_const (x j) (x i)

theorem gradient_slice_derivative (epsilon : ℝ) (x : Spatial)
    (hq : 0 < denominator epsilon x) (i j : Fin 3) :
    HasDerivAt (fun t => spatialDeriv (newton epsilon) (Function.update x j t) i)
      (3*x i*x j*denominator epsilon x^(-5/2 : ℝ) -
        (if i=j then 1 else 0)*denominator epsilon x^(-3/2 : ℝ)) (x j) := by
  have hpos : 0 < denominator epsilon (Function.update x j (x j)) := by simpa
  have hd := denominator_power_derivative epsilon x j (x j) (-3/2) hpos
  simp only [Function.update_eq_self] at hd
  have hc : Continuous (fun t => denominator epsilon (Function.update x j t)) := by
    simp only [denominator,spatialSquare_update]
    fun_prop
  have he : (fun t => spatialDeriv (newton epsilon) (Function.update x j t) i) =ᶠ[𝓝 (x j)]
      (fun t => -(Function.update x j t i)*
        denominator epsilon (Function.update x j t)^(-3/2 : ℝ)) := by
    have hp := (isOpen_lt continuous_const hc).mem_nhds hpos
    filter_upwards [hp] with t ht
    exact actual_gradient epsilon _ ht i
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert (coordinate_slice_derivative x i j).neg.mul hd using 1
  simp only [Function.update_eq_self]
  norm_num
  ring

theorem actual_hessian (epsilon : ℝ) (x : Spatial)
    (hq : 0 < denominator epsilon x) (i j : Fin 3) :
    hessian (newton epsilon) x i j =
      3*x i*x j*denominator epsilon x^(-5/2 : ℝ) -
        (if i=j then 1 else 0)*denominator epsilon x^(-3/2 : ℝ) :=
  (gradient_slice_derivative epsilon x hq i j).deriv

end KWNewtonKernel
