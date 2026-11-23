import KernelDerivativeParameter
import HolderCenteredMajorantKernel

/-! The far part of the actual differentiated potential is integrable and
converges uniformly in every center. Only an integrable continuous source
and a fixed plateau in the cutoff are used. -/
set_option autoImplicit false
noncomputable section
namespace KWKernelDerivativeFar
open KWTargetPerturbation KWDiracKernel KWKernelDerivativeBounds
open KWKernelDerivativeParameter KWHolderCenteredMajorant
open KWStaticKWDerivatives (coordDeriv)
open MeasureTheory Set Filter
open scoped Topology

def farKernel (epsilon : ℝ) (eta : Point → ℝ) (i : Fin 4) (r c : Fin 8)
    (z : Point) : ℝ :=
  (1-eta z)*coordDeriv (fun w => kernel epsilon w r c) z i

def farDerivative (epsilon : ℝ) (eta g : Point → ℝ) (i : Fin 4)
    (r c : Fin 8) (x : Point) : ℝ :=
  ∫ z, farKernel epsilon eta i r c z * g (x-z)

theorem far_kernel_bound (epsilon A delta : ℝ) (hA : 0≤A) (hd : 0<delta)
    (eta : Point → ℝ) (he : ∀z,|1-eta z|≤A)
    (hp : EqOn eta (fun _ => 1) (Metric.ball (0:Point) delta))
    (i : Fin 4) (r c : Fin 8) (z : Point) :
    |farKernel epsilon eta i r c z| ≤ 17*A*delta^(-4:ℝ) := by
  by_cases hz : z ∈ Metric.ball (0:Point) delta
  · simp only [farKernel,hp hz,sub_self,zero_mul,abs_zero]
    positivity
  · have hn : delta≤‖z‖ := by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hz
    have hz0 : z≠0 := norm_pos_iff.mp (hd.trans_le hn)
    unfold farKernel
    rw [abs_mul]
    calc
      _ ≤ A*(17*‖z‖^(-4:ℝ)) :=
        mul_le_mul (he z) (kernel_derivative_bound epsilon z hz0 i r c) (abs_nonneg _) hA
      _ ≤ A*(17*delta^(-4:ℝ)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hd hn (by norm_num : (-4:ℝ)≤0)) (by norm_num)) hA
      _ = _ := by ring

theorem far_kernel_parameter_bound (epsilon A delta : ℝ) (hA : 0≤A) (hd : 0<delta)
    (eta : Point → ℝ) (he : ∀z,|1-eta z|≤A)
    (hp : EqOn eta (fun _ => 1) (Metric.ball (0:Point) delta))
    (i : Fin 4) (r c : Fin 8) (z : Point) :
    |farKernel epsilon eta i r c z - farKernel 0 eta i r c z| ≤
      50*A*epsilon^2*delta^(-6:ℝ) := by
  by_cases hz : z ∈ Metric.ball (0:Point) delta
  · simp only [farKernel,hp hz,sub_self,zero_mul,abs_zero]
    positivity
  · have hn : delta≤‖z‖ := by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hz
    have hz0 : z≠0 := norm_pos_iff.mp (hd.trans_le hn)
    simp only [farKernel,←mul_sub,abs_mul]
    calc
      _ ≤ A*(50*epsilon^2*‖z‖^(-6:ℝ)) :=
        mul_le_mul (he z) (kernel_derivative_parameter_bound epsilon z hz0 i r c)
          (abs_nonneg _) hA
      _ ≤ A*(50*epsilon^2*delta^(-6:ℝ)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hd hn (by norm_num : (-6:ℝ)≤0)) (by positivity)) hA
      _ = _ := by ring

theorem far_integrand_measurable (epsilon : ℝ) (eta g : Point → ℝ)
    (hc : Continuous eta) (hgc : Continuous g) (i : Fin 4) (r c : Fin 8) (x : Point) :
    AEStronglyMeasurable (fun z => farKernel epsilon eta i r c z*g (x-z)) volume := by
  exact (((continuous_const.sub hc).aestronglyMeasurable.mul
    (coordinate_derivative_measurable_ae epsilon i r c)).mul
      (hgc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)

theorem far_integrable (epsilon A delta : ℝ) (hA : 0≤A) (hd : 0<delta)
    (eta g : Point → ℝ) (hc : Continuous eta) (hgc : Continuous g) (hg : Integrable g)
    (he : ∀z,|1-eta z|≤A)
    (hp : EqOn eta (fun _ => 1) (Metric.ball (0:Point) delta))
    (i : Fin 4) (r c : Fin 8) (x : Point) :
    Integrable (fun z => farKernel epsilon eta i r c z*g (x-z)) := by
  apply ((hg.norm.comp_sub_left x).const_mul (17*A*delta^(-4:ℝ))).mono'
    (far_integrand_measurable epsilon eta g hc hgc i r c x)
  exact Eventually.of_forall (fun z => by
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (far_kernel_bound epsilon A delta hA hd eta he hp i r c z)
      (norm_nonneg _))

theorem far_derivative_bound (epsilon A delta : ℝ) (hA : 0≤A) (hd : 0<delta)
    (eta g : Point → ℝ) (hc : Continuous eta) (hgc : Continuous g) (hg : Integrable g)
    (he : ∀z,|1-eta z|≤A)
    (hp : EqOn eta (fun _ => 1) (Metric.ball (0:Point) delta))
    (i : Fin 4) (r c : Fin 8) (x : Point) :
    |farDerivative epsilon eta g i r c x| ≤
      17*A*delta^(-4:ℝ)*(∫z,|g z|) := by
  rw [←Real.norm_eq_abs]
  calc
    _ ≤ ∫z,‖farKernel epsilon eta i r c z*g (x-z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫z,(17*A*delta^(-4:ℝ))*‖g (x-z)‖ := by
      apply integral_mono_ae (far_integrable epsilon A delta hA hd eta g hc hgc hg he hp i r c x).norm
        ((hg.norm.comp_sub_left x).const_mul _)
      filter_upwards [] with z
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (far_kernel_bound epsilon A delta hA hd eta he hp i r c z)
        (norm_nonneg _)
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (fun t => (17*A*delta^(-4:ℝ))*t)
        (integral_sub_left_eq_self (fun z : Point => ‖g z‖) volume x)

theorem far_derivative_parameter_bound (epsilon A delta : ℝ) (hA : 0≤A) (hd : 0<delta)
    (eta g : Point → ℝ) (hc : Continuous eta) (hgc : Continuous g) (hg : Integrable g)
    (he : ∀z,|1-eta z|≤A)
    (hp : EqOn eta (fun _ => 1) (Metric.ball (0:Point) delta))
    (i : Fin 4) (r c : Fin 8) (x : Point) :
    |farDerivative epsilon eta g i r c x - farDerivative 0 eta g i r c x| ≤
      50*A*epsilon^2*delta^(-6:ℝ)*(∫z,|g z|) := by
  unfold farDerivative
  rw [←integral_sub (far_integrable epsilon A delta hA hd eta g hc hgc hg he hp i r c x)
    (far_integrable 0 A delta hA hd eta g hc hgc hg he hp i r c x),←Real.norm_eq_abs]
  calc
    _ ≤ ∫z,‖farKernel epsilon eta i r c z*g (x-z)-farKernel 0 eta i r c z*g (x-z)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫z,(50*A*epsilon^2*delta^(-6:ℝ))*‖g (x-z)‖ := by
      apply integral_mono_ae ((far_integrable epsilon A delta hA hd eta g hc hgc hg he hp i r c x).sub
        (far_integrable 0 A delta hA hd eta g hc hgc hg he hp i r c x)).norm
        ((hg.norm.comp_sub_left x).const_mul _)
      filter_upwards [] with z
      change ‖farKernel epsilon eta i r c z*g (x-z)-farKernel 0 eta i r c z*g (x-z)‖ ≤ _
      rw [←sub_mul,norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (far_kernel_parameter_bound epsilon A delta hA hd eta he hp i r c z)
        (norm_nonneg _)
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (fun t => (50*A*epsilon^2*delta^(-6:ℝ))*t)
        (integral_sub_left_eq_self (fun z : Point => ‖g z‖) volume x)

theorem far_derivative_tendstoUniformly (A delta : ℝ) (hA : 0≤A) (hd : 0<delta)
    (eta g : Point → ℝ) (hc : Continuous eta) (hgc : Continuous g) (hg : Integrable g)
    (he : ∀z,|1-eta z|≤A)
    (hp : EqOn eta (fun _ => 1) (Metric.ball (0:Point) delta))
    (i : Fin 4) (r c : Fin 8) :
    TendstoUniformly (fun epsilon : ℝ => farDerivative epsilon eta g i r c)
      (farDerivative 0 eta g i r c) (𝓝 0) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro e he0
  have ht : Tendsto (fun epsilon : ℝ => 50*A*epsilon^2*delta^(-6:ℝ)*(∫z,|g z|))
      (𝓝 0) (𝓝 0) := by
    have hc' : Continuous (fun epsilon : ℝ => 50*A*epsilon^2*delta^(-6:ℝ)*(∫z,|g z|)) := by fun_prop
    simpa using hc'.tendsto 0
  filter_upwards [ht.eventually (gt_mem_nhds he0)] with epsilon heps
  intro x
  rw [dist_comm,Real.dist_eq]
  exact (far_derivative_parameter_bound epsilon A delta hA hd eta g hc hgc hg he hp i r c x).trans_lt heps

end KWKernelDerivativeFar
