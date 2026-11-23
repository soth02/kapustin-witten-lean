import ScalarHessianConsumerAnnulus

/-! The annular terms cost only the scalar value bound. All their actual
integrability is established before the finite-volume estimates. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarHessianConsumer
open KWA3ScalarRescaleDefs MeasureTheory Set Metric Filter
open KWNewtonKernel (newton)
open scoped ContDiff Topology

theorem cutoff_error_zero_outside (chi k : Spatial→ℝ) (z : Spatial)
    (hz : z∉tsupport chi) : cutoffError chi k z=0 := by
  obtain ⟨hg,hh⟩ := cutoff_derivatives_zero chi z 0 (not_mem_tsupport_iff_eventuallyEq.mp hz)
  simp [cutoffError,laplacian,hg,hh]

theorem annular_source_integral (chi : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi)
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1)
    (B : ℝ) (hB : 0≤B) (hG : ∀z i,|spatialDeriv chi z i|≤B)
    (hH : ∀z i j,|hessian chi z i j|≤B)
    (epsilon : ℝ) (he : epsilon≠0) (i j : Fin 3)
    (f : Spatial→ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (A : ℝ) (hA : 0≤A) (hvalue : ∀z∈tsupport chi,|f z|≤A) :
    Integrable (fun z=>f z*cutoffError chi (fun w=>hessian (newton epsilon) w i j) z) ∧
    |∫z,f z*cutoffError chi (fun w=>hessian (newton epsilon) w i j) z|≤
      (A*(6*B*annularT+3*B*annularH))*(volume (tsupport chi)).toReal := by
  have hN := KWNewtonKernel.newton_smooth epsilon he
  have hk := derivative_smooth _ (derivative_smooth _ hN i) j
  refine ⟨compact_product_integrable _ _ hf.continuous
    (cutoff_error_smooth _ _ hc hk).continuous (cutoff_error_compact _ _ hc hcc),?_⟩
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=tsupport chi)
    (fun z hz=>by rw [cutoff_error_zero_outside chi _ z hz,mul_zero])]
  have hb : ∀z∈tsupport chi,
      ‖f z*cutoffError chi (fun w=>hessian (newton epsilon) w i j) z‖≤
        A*(6*B*annularT+3*B*annularH) := by
    intro z hz
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hvalue z hz) (cutoff_error_bound chi ho B hB hG hH epsilon i j z)
      (abs_nonneg _) hA
  exact norm_setIntegral_le_of_norm_le_const hcc.measure_lt_top hb

theorem cutoff_hessian_newton_integral (chi : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi)
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1)
    (B : ℝ) (hB : 0≤B) (hH : ∀z i j,|hessian chi z i j|≤B)
    (epsilon : ℝ) (he : epsilon≠0) (i j : Fin 3) :
    Integrable (fun z=>newton epsilon z*hessian chi z i j) ∧
    |∫z,newton epsilon z*hessian chi z i j|≤
      (annularN*B)*(volume (tsupport chi)).toReal := by
  have hN := KWNewtonKernel.newton_smooth epsilon he
  refine ⟨compact_product_integrable _ _ hN.continuous
    (derivative_smooth _ (derivative_smooth chi hc i) j).continuous
    (derivative_compact _ (derivative_smooth chi hc i) (derivative_compact chi hc hcc i) j),?_⟩
  have hout (z : Spatial) (hz : z∉tsupport chi) : newton epsilon z*hessian chi z i j=0 := by
    obtain ⟨_,hh⟩ := cutoff_derivatives_zero chi z 0 (not_mem_tsupport_iff_eventuallyEq.mp hz)
    rw [hh i j,mul_zero]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=tsupport chi) hout]
  have hb : ∀z∈tsupport chi,‖newton epsilon z*hessian chi z i j‖≤annularN*B := by
    intro z _hz
    rw [Real.norm_eq_abs]
    by_cases hz : z∈ball (0:Spatial) (1/16)
    · have hnear : chi =ᶠ[𝓝 z] fun _=>1 := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact ho w hw
      obtain ⟨_,hh⟩ := cutoff_derivatives_zero chi z 1 hnear
      rw [hh i j,mul_zero,abs_zero]
      dsimp [annularN]
      positivity
    · have hn : (1/16:ℝ)≤‖z‖ := by simpa only [mem_ball,dist_zero_right,not_lt] using hz
      rw [abs_mul]
      exact mul_le_mul (annular_kernel_bounds epsilon z hn).1 (hH z i j)
        (abs_nonneg _) (by dsimp [annularN]; positivity)
  exact norm_setIntegral_le_of_norm_le_const hcc.measure_lt_top hb

theorem mean_hessian_identity (chi : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi)
    (epsilon : ℝ) (he : epsilon≠0) (i j : Fin 3) :
    (∫z,chi z*hessian (newton epsilon) z i j)=
      ∫z,newton epsilon z*hessian chi z j i := by
  rw [integral_mul_hessian _ chi (KWNewtonKernel.newton_smooth epsilon he) hc hcc j i]
  apply integral_congr_ae
  filter_upwards [] with z
  ring

end KWScalarHessianConsumer
