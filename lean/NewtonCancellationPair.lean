import NewtonCancellationKernel
import NewtonKernelBounds

/-! The actual regularized Newton Hessian paired with a Holder source
increment. The source is measurable only on the stated local cube. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonCancellation
open KWNewtonKernel MeasureTheory Set Filter Metric Real
open KWA3ScalarRescaleDefs (hessian)
open scoped Topology

def hessianIncrement (epsilon R : ℝ) (g : Spatial→ℝ) (i j : Fin 3) : Spatial→ℝ :=
  fun x=>hessian (newton epsilon) x i j*increment R g x

theorem hessian_increment_aestronglyMeasurable (epsilon R : ℝ) (g : Spatial→ℝ)
    (hg : AEStronglyMeasurable g (volume.restrict (scalarBox R))) (i j : Fin 3) :
    AEStronglyMeasurable (hessianIncrement epsilon R g i j) volume :=
  (hessian_aestronglyMeasurable epsilon i j).mul (increment_aestronglyMeasurable R g hg)

theorem hessian_increment_majorant (epsilon R F : ℝ) (hF : 0≤F) (g : Spatial→ℝ)
    (hh : ∀x∈scalarBox R,|g x-g 0|≤F*‖x‖^(1/3:ℝ)) (i j : Fin 3) :
    ∀ᵐx : Spatial,‖hessianIncrement epsilon R g i j x‖≤(4*F)*productMajorant R x := by
  filter_upwards [ae_coordinates_nonzero] with x hx
  by_cases hmem : x∈scalarBox R
  · have hn : ‖x‖≤R := (by simpa [scalarBox,mem_ball,dist_zero_right] using hmem : ‖x‖<R).le
    have hzero : x≠0 := fun he=>hx 0 (congrFun he 0)
    rw [hessianIncrement,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    calc
      _ ≤ (4*‖x‖^(-3:ℝ))*(F*‖x‖^(1/3:ℝ)) :=
        mul_le_mul (actual_hessian_bound epsilon x hzero i j)
          (increment_bound R F hF g hh x) (abs_nonneg _)
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg x) _))
      _ = (4*F)*‖x‖^(-8/3:ℝ) := by
        rw [show (4*‖x‖^(-3:ℝ))*(F*‖x‖^(1/3:ℝ))=
          (4*F)*(‖x‖^(-3:ℝ)*‖x‖^(1/3:ℝ)) by ring,cancelled_power x hzero]
      _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_power_bound R x hn hx) (by positivity)
  · simp only [hessianIncrement,increment,indicator_of_not_mem hmem,mul_zero,norm_zero]
    exact mul_nonneg (by positivity) (product_nonneg R x)

theorem hessian_increment_integrable (epsilon R F : ℝ) (hF : 0≤F) (g : Spatial→ℝ)
    (hg : AEStronglyMeasurable g (volume.restrict (scalarBox R)))
    (hh : ∀x∈scalarBox R,|g x-g 0|≤F*‖x‖^(1/3:ℝ)) (i j : Fin 3) :
    Integrable (hessianIncrement epsilon R g i j) :=
  ((product_integrable R).const_mul (4*F)).mono'
    (hessian_increment_aestronglyMeasurable epsilon R g hg i j)
    (hessian_increment_majorant epsilon R F hF g hh i j)

theorem hessian_increment_norm_integral (epsilon R F : ℝ) (hR : 0≤R) (hF : 0≤F)
    (g : Spatial→ℝ) (hg : AEStronglyMeasurable g (volume.restrict (scalarBox R)))
    (hh : ∀x∈scalarBox R,|g x-g 0|≤F*‖x‖^(1/3:ℝ)) (i j : Fin 3) :
    ∫x : Spatial,‖hessianIncrement epsilon R g i j x‖≤23328*F*R^(1/3:ℝ) := by
  calc
    _ ≤ ∫x : Spatial,(4*F)*productMajorant R x :=
      integral_mono_ae (hessian_increment_integrable epsilon R F hF g hg hh i j).norm
        ((product_integrable R).const_mul (4*F))
        (hessian_increment_majorant epsilon R F hF g hh i j)
    _ = _ := by rw [integral_const_mul,product_integral R hR]; ring

theorem hessian_increment_integral_bound (epsilon R F : ℝ) (hR : 0≤R) (hF : 0≤F)
    (g : Spatial→ℝ) (hg : AEStronglyMeasurable g (volume.restrict (scalarBox R)))
    (hh : ∀x∈scalarBox R,|g x-g 0|≤F*‖x‖^(1/3:ℝ)) (i j : Fin 3) :
    |∫x : Spatial,hessianIncrement epsilon R g i j x|≤23328*F*R^(1/3:ℝ) :=
  (norm_integral_le_integral_norm _).trans
    (hessian_increment_norm_integral epsilon R F hR hF g hg hh i j)

theorem hessian_increment_tendsto_zero (R F : ℝ) (hF : 0≤F) (g : Spatial→ℝ)
    (hg : AEStronglyMeasurable g (volume.restrict (scalarBox R)))
    (hh : ∀x∈scalarBox R,|g x-g 0|≤F*‖x‖^(1/3:ℝ)) (i j : Fin 3) :
    Tendsto (fun epsilon : ℝ=>∫x : Spatial,hessianIncrement epsilon R g i j x)
      (𝓝 0) (𝓝 (∫x : Spatial,hessianIncrement 0 R g i j x)) := by
  apply tendsto_integral_filter_of_dominated_convergence ((4*F) • productMajorant R)
  · exact Eventually.of_forall (fun epsilon=>
      hessian_increment_aestronglyMeasurable epsilon R g hg i j)
  · exact Eventually.of_forall (fun epsilon=>hessian_increment_majorant epsilon R F hF g hh i j)
  · exact (product_integrable R).const_mul (4*F)
  · filter_upwards [ae_coordinates_nonzero] with x hx
    have hn : x≠0 := fun he=>hx 0 (congrFun he 0)
    exact (hessian_tendsto_zero x hn i j).mul tendsto_const_nhds

end KWNewtonCancellation
