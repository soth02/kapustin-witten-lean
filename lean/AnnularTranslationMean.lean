import AnnularTranslationLimit

/-! The constant-source cancellation term also has a genuine annular limit. -/
noncomputable section
set_option autoImplicit false
namespace KWAnnularTranslation
open KWA3ScalarRescaleDefs KWScalarHessianConsumer MeasureTheory Set Metric Filter
open KWNewtonKernel (newton denominator denominator_pos_off_origin denominator_continuous)
open scoped ContDiff Topology

theorem newton_tendsto_zero (z : Spatial) (hz : z≠0) :
    Tendsto (fun epsilon : ℝ=>newton epsilon z) (𝓝 0) (𝓝 (newton 0 z)) := by
  have hd : Continuous (fun epsilon : ℝ=>denominator epsilon z) := by
    unfold denominator
    fun_prop
  exact (hd.tendsto 0).rpow_const (p:=(-1/2:ℝ))
    (Or.inl (denominator_pos_off_origin 0 z hz).ne')

theorem mean_integrand_tendsto_zero (chi : Spatial→ℝ)
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1) (z : Spatial) (i j : Fin 3) :
    Tendsto (fun epsilon : ℝ=>newton epsilon z*hessian chi z i j)
      (𝓝 0) (𝓝 (newton 0 z*hessian chi z i j)) := by
  by_cases hz : z=0
  · subst z
    have he : chi =ᶠ[𝓝 (0:Spatial)] fun _=>1 := by
      filter_upwards [isOpen_ball.mem_nhds (by simp : (0:Spatial)∈ball 0 (1/16:ℝ))] with w hw
      exact ho w hw
    have hh := (cutoff_derivatives_zero chi 0 1 he).2 i j
    simp_rw [hh,mul_zero]
    exact tendsto_const_nhds
  · exact (newton_tendsto_zero z hz).mul tendsto_const_nhds

theorem mean_integrand_bound (chi : Spatial→ℝ)
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1)
    (B : ℝ) (hB : 0≤B) (hH : ∀z i j,|hessian chi z i j|≤B)
    (epsilon : ℝ) (i j : Fin 3) (z : Spatial) :
    |newton epsilon z*hessian chi z i j|≤annularN*B := by
  by_cases hz : z∈ball (0:Spatial) (1/16)
  · have he : chi =ᶠ[𝓝 z] fun _=>1 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact ho w hw
    have hh := (cutoff_derivatives_zero chi z 1 he).2 i j
    rw [hh,mul_zero,abs_zero]
    exact mul_nonneg (by dsimp [annularN]; positivity) hB
  · have hz' : (1/16:ℝ)≤‖z‖ := by simpa only [mem_ball,dist_zero_right,not_lt] using hz
    rw [abs_mul]
    exact mul_le_mul (annular_kernel_bounds epsilon z hz').1 (hH z i j)
      (abs_nonneg _) (by dsimp [annularN]; positivity)

theorem actual_mean_integral_tendsto (chi : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi)
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1) (i j : Fin 3) :
    Tendsto (fun epsilon : ℝ=>∫z,newton epsilon z*hessian chi z i j)
      (𝓝 0) (𝓝 (∫z,newton 0 z*hessian chi z i j)) := by
  obtain ⟨B,hB,_hG,hH⟩ := cutoff_jet_bound chi hc hcc
  have hm (epsilon : ℝ) : AEStronglyMeasurable
      (fun z=>newton epsilon z*hessian chi z i j) volume :=
    (((denominator_continuous epsilon).measurable.pow_const (-1/2:ℝ)).mul
      (derivative_smooth _ (derivative_smooth chi hc i) j).continuous.measurable).aestronglyMeasurable
  have hbound : Integrable ((tsupport chi).indicator (fun _ : Spatial=>annularN*B)) :=
    (continuous_const.continuousOn.integrableOn_compact hcc).integrable_indicator
      isClosed_closure.measurableSet
  apply tendsto_integral_filter_of_dominated_convergence
    (bound:=(tsupport chi).indicator (fun _ : Spatial=>annularN*B))
    (Eventually.of_forall hm)
    (Eventually.of_forall (fun epsilon=>Eventually.of_forall (fun z=>?_)))
    hbound (Eventually.of_forall (fun z=>mean_integrand_tendsto_zero chi ho z i j))
  by_cases hz : z∈tsupport chi
  · rw [indicator_of_mem hz,Real.norm_eq_abs]
    exact mean_integrand_bound chi ho B hB hH epsilon i j z
  · have hh := (cutoff_derivatives_zero chi z 0
      (not_mem_tsupport_iff_eventuallyEq.mp hz)).2 i j
    rw [indicator_of_not_mem hz,hh,mul_zero,norm_zero]

end KWAnnularTranslation
