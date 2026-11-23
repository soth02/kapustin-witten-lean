import KernelFractionalDifference
import FractionalMajorantIntegral
import KernelActualRows

/-! Quantitative compact-source kernel translation estimate. The window
is finite; no untruncated all-space L1 difference estimate is asserted. -/
set_option autoImplicit false
noncomputable section
namespace KWKernelConvolutionHolder
open KWTargetPerturbation KWDiracKernel KWKernelActualRows
open KWKernelFractionalDifference KWFractionalMajorant
open MeasureTheory Filter

theorem ae_shifted_coordinates_nonzero (a : Point) :
    ∀ᵐx:Point,∀i:Fin 4,(a-x) i≠0 := by
  have hi (i:Fin 4) : ∀ᵐx:Point,x i≠a i :=
    Measure.ae_eval_ne (fun _:Fin 4=>(volume:Measure ℝ)) i (a i)
  filter_upwards [ae_all_iff.mpr hi] with x hx
  intro i hh
  exact hx i ((sub_eq_zero.mp hh).symm)

theorem convolution_difference_bound (epsilon : ℝ) (x x' : Point) (r c : Fin 8)
    (f : Point→ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (M : ℝ) (hM : 0≤M) (hb : ∀y,|f y|≤M)
    (hw : ∀y,f y≠0→‖x-y‖≤1 ∧ ‖x'-y‖≤1) :
    |(∫y:Point,kernel epsilon (x-y) r c*f y)-
      (∫y:Point,kernel epsilon (x'-y) r c*f y)| ≤
      (1088*(20736+20736):ℝ)*M*‖x-x'‖^(1/3:ℝ) := by
  let B : Point→ℝ := fun y=>
    (1088*‖x-x'‖^(1/3:ℝ)*M)*(productMajorant 1 (x-y)+productMajorant 1 (x'-y))
  have hB : Integrable B :=
    ((reflected_product_integrable_one x).add (reflected_product_integrable_one x')).const_mul _
  have hbound : ∀ᵐy:Point,‖(kernel epsilon (x-y) r c-kernel epsilon (x'-y) r c)*f y‖≤B y := by
    filter_upwards [ae_shifted_coordinates_nonzero x,ae_shifted_coordinates_nonzero x'] with y hy hy'
    by_cases hfy : f y=0
    · simp only [hfy,mul_zero,norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)) hM)
        (add_nonneg (product_nonneg 1 _) (product_nonneg 1 _))
    have hxy : x-y≠0 := fun h=>hy 0 (congrFun h 0)
    have hxy' : x'-y≠0 := fun h=>hy' 0 (congrFun h 0)
    have hk := fractional_kernel_difference epsilon (x-y) (x'-y) hxy hxy' r c
    have he : (x-y)-(x'-y)=x-x' := by abel
    rw [he] at hk
    have hp := add_le_add (inverse_power_bound 1 (x-y) (hw y hfy).1 hy)
      (inverse_power_bound 1 (x'-y) (hw y hfy).2 hy')
    have hfac : 0≤1088*‖x-x'‖^(1/3:ℝ) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
    have hk' := hk.trans (mul_le_mul_of_nonneg_left hp hfac)
    rw [Real.norm_eq_abs,abs_mul]
    calc
      _ ≤ (1088*‖x-x'‖^(1/3:ℝ)*(productMajorant 1 (x-y)+productMajorant 1 (x'-y)))*M :=
        mul_le_mul hk' (hb y) (abs_nonneg _) (mul_nonneg hfac
          (add_nonneg (product_nonneg 1 _) (product_nonneg 1 _)))
      _ = B y := by dsimp [B];ring
  have h1 := reflected_kernel_integrable epsilon x r c f hf hc
  have h2 := reflected_kernel_integrable epsilon x' r c f hf hc
  calc
    _ = ‖∫y:Point,(kernel epsilon (x-y) r c-kernel epsilon (x'-y) r c)*f y‖ := by
      rw [←integral_sub h1 h2,Real.norm_eq_abs]
      congr 2
      funext y
      ring
    _ ≤ ∫y:Point,B y := norm_integral_le_of_norm_le hB hbound
    _ = _ := by
      dsimp [B]
      rw [integral_const_mul,integral_add (reflected_product_integrable_one x)
        (reflected_product_integrable_one x'),reflected_product_integral_one,
        reflected_product_integral_one]
      ring

end KWKernelConvolutionHolder
