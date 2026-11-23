import NewtonCancellationMeasure
import NewtonKernelDerivatives

/-! Measurability and the off-origin limit of the actual Newton Hessian.
No derivative value at the singular point is used in an integral. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonCancellation
open KWNewtonKernel MeasureTheory Filter Set
open KWA3ScalarRescaleDefs (hessian)
open scoped Topology

theorem hessian_aestronglyMeasurable (epsilon : ℝ) (i j : Fin 3) :
    AEStronglyMeasurable (fun x : Spatial=>hessian (newton epsilon) x i j) volume := by
  let H : Spatial→ℝ := fun x=>3*x i*x j*denominator epsilon x^(-5/2:ℝ)-
    (if i=j then 1 else 0)*denominator epsilon x^(-3/2:ℝ)
  have hm : Measurable H := by
    exact (((measurable_const.mul (measurable_pi_apply i)).mul (measurable_pi_apply j)).mul
      ((denominator_continuous epsilon).measurable.pow_const _)).sub
      (measurable_const.mul ((denominator_continuous epsilon).measurable.pow_const _))
  apply hm.aestronglyMeasurable.congr
  filter_upwards [ae_coordinates_nonzero] with x hx
  have hn : x≠0 := fun he=>hx 0 (congrFun he 0)
  exact (actual_hessian epsilon x (denominator_pos_off_origin epsilon x hn) i j).symm

theorem hessian_tendsto_zero (x : Spatial) (hx : x≠0) (i j : Fin 3) :
    Tendsto (fun epsilon : ℝ=>hessian (newton epsilon) x i j)
      (𝓝 0) (𝓝 (hessian (newton 0) x i j)) := by
  have hd : Continuous (fun epsilon : ℝ=>denominator epsilon x) := by
    unfold denominator
    fun_prop
  have hp : 0<denominator 0 x := denominator_pos_off_origin 0 x hx
  have h5 := (hd.tendsto 0).rpow_const (p:=(-5/2:ℝ)) (Or.inl hp.ne')
  have h3 := (hd.tendsto 0).rpow_const (p:=(-3/2:ℝ)) (Or.inl hp.ne')
  have he : (fun epsilon : ℝ=>hessian (newton epsilon) x i j)=
      (fun epsilon=>3*x i*x j*denominator epsilon x^(-5/2:ℝ)-
        (if i=j then 1 else 0)*denominator epsilon x^(-3/2:ℝ)) := by
    funext epsilon
    exact actual_hessian epsilon x (denominator_pos_off_origin epsilon x hx) i j
  rw [he,actual_hessian 0 x hp i j]
  exact (tendsto_const_nhds.mul h5).sub (tendsto_const_nhds.mul h3)

end KWNewtonCancellation
