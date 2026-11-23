import AnnularTranslationSmooth
import NewtonCancellationKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The cutoff error converges through the actual Newton regularization.
The domination comes from the fixed annulus, not from any derivative of f. -/
noncomputable section
set_option autoImplicit false
namespace KWAnnularTranslation
open KWA3ScalarRescaleDefs KWScalarHessianConsumer MeasureTheory Set Metric Filter
open KWNewtonKernel (newton denominator denominator_pos_off_origin actual_third)
open scoped ContDiff Topology

theorem third_tendsto_zero (z : Spatial) (hz : z≠0) (i j k : Fin 3) :
    Tendsto (fun epsilon : ℝ=>spatialDeriv (fun w=>hessian (newton epsilon) w i j) z k)
      (𝓝 0) (𝓝 (spatialDeriv (fun w=>hessian (newton 0) w i j) z k)) := by
  have hd : Continuous (fun epsilon : ℝ=>denominator epsilon z) := by
    unfold denominator
    fun_prop
  have hp := denominator_pos_off_origin 0 z hz
  have h7 := (hd.tendsto 0).rpow_const (p:=(-7/2:ℝ)) (Or.inl hp.ne')
  have h5 := (hd.tendsto 0).rpow_const (p:=(-5/2:ℝ)) (Or.inl hp.ne')
  have he : (fun epsilon : ℝ=>spatialDeriv (fun w=>hessian (newton epsilon) w i j) z k)=
      fun epsilon=>-15*z i*z j*z k*denominator epsilon z^(-7/2:ℝ)+
        3*((if i=k then 1 else 0)*z j+(if j=k then 1 else 0)*z i+
          (if i=j then 1 else 0)*z k)*denominator epsilon z^(-5/2:ℝ) := by
    funext epsilon
    exact actual_third epsilon z (denominator_pos_off_origin epsilon z hz) i j k
  rw [he,actual_third 0 z hp i j k]
  exact (tendsto_const_nhds.mul h7).add (tendsto_const_nhds.mul h5)

theorem actual_error_tendsto_zero (chi : Spatial→ℝ)
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1) (z : Spatial) (i j : Fin 3) :
    Tendsto (fun epsilon : ℝ=>cutoffError chi (fun w=>hessian (newton epsilon) w i j) z)
      (𝓝 0) (𝓝 (cutoffError chi (fun w=>hessian (newton 0) w i j) z)) := by
  by_cases hz : z=0
  · subst z
    have he (epsilon : ℝ) := cutoff_error_zero_inside chi
      (fun w=>hessian (newton epsilon) w i j) ho 0 (by simp)
    simp_rw [he]
    exact tendsto_const_nhds
  · unfold cutoffError
    exact (tendsto_const_nhds.mul
      (((tendsto_const_nhds.mul (third_tendsto_zero z hz i j 0)).add
        (tendsto_const_nhds.mul (third_tendsto_zero z hz i j 1))).add
        (tendsto_const_nhds.mul (third_tendsto_zero z hz i j 2)))).add
      (tendsto_const_nhds.mul (KWNewtonCancellation.hessian_tendsto_zero z hz i j))

theorem actual_error_integral_tendsto (chi : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi)
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1)
    (f : Spatial→ℝ) (hf : Continuous f) (i j : Fin 3) :
    Tendsto (fun epsilon : ℝ=>∫z,f z*cutoffError chi (fun w=>hessian (newton epsilon) w i j) z)
      (𝓝 0) (𝓝 (∫z,f z*cutoffError chi (fun w=>hessian (newton 0) w i j) z)) := by
  obtain ⟨B,hB,hG,hH⟩ := cutoff_jet_bound chi hc hcc
  let D := 6*B*annularT+3*B*annularH
  have hbound : Integrable (fun z=>((tsupport chi).indicator (fun z=>|f z| * D)) z) :=
    (hf.norm.mul continuous_const).continuousOn.integrableOn_compact hcc |>.integrable_indicator
      isClosed_closure.measurableSet
  apply tendsto_integral_filter_of_dominated_convergence
    (bound:=fun z=>((tsupport chi).indicator (fun z=>|f z| * D)) z)
    (Eventually.of_forall (fun epsilon=>(hf.mul
      (actual_error_smooth chi hc ho epsilon i j).continuous).aestronglyMeasurable))
    (Eventually.of_forall (fun epsilon=>Eventually.of_forall (fun z=>?_)))
    hbound (Eventually.of_forall (fun z=>tendsto_const_nhds.mul
      (actual_error_tendsto_zero chi ho z i j)))
  by_cases hz : z∈tsupport chi
  · dsimp only
    rw [indicator_of_mem hz,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (cutoff_error_bound chi ho B hB hG hH epsilon i j z) (abs_nonneg _)
  · dsimp only
    rw [indicator_of_not_mem hz,cutoff_error_zero_outside chi _ z hz,mul_zero,norm_zero]

end KWAnnularTranslation
