import TruncatedNewtonScaling
import ScalarHessianConsumerAnnularIntegrals

/-! Signed means of the actual Hessian are uniformly bounded for any fixed
smooth compact cutoff that is constant near the origin. -/
set_option autoImplicit false
noncomputable section
namespace KWTruncatedNewton
open KWNewtonKernel KWScalarHessianConsumer MeasureTheory Set Metric Filter
open KWA3ScalarRescaleDefs (hessian)
open scoped ContDiff Topology

theorem regularized_cutoff_integrable (chi : Spatial→ℝ)
    (hc : Continuous chi) (hcc : HasCompactSupport chi)
    (epsilon : ℝ) (he : epsilon≠0) (i j : Fin 3) :
    Integrable (fun z=>chi z*hessian (newton epsilon) z i j) := by
  have hN := newton_smooth epsilon he
  have hK := (derivative_smooth _ (derivative_smooth _ hN i) j).continuous
  simpa only [mul_comm] using compact_product_integrable _ chi hK hc hcc

theorem fixed_mean_bound (chi : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi)
    (r : ℝ) (hr : 0<r) (ho : ∀z∈ball (0:Spatial) r,chi z=1) :
    ∃ C : ℝ,0≤C ∧ ∀epsilon : ℝ,epsilon≠0→∀i j : Fin 3,
      |∫z,chi z*hessian (newton epsilon) z i j|≤C := by
  obtain ⟨B,hB,_hG,hH⟩ := cutoff_jet_bound chi hc hcc
  let C : ℝ := (r^(-1:ℝ)*B)*(volume (tsupport chi)).toReal
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro epsilon he i j
  rw [mean_hessian_identity chi hc hcc epsilon he i j]
  have hout (z : Spatial) (hz : z∉tsupport chi) : newton epsilon z*hessian chi z j i=0 := by
    obtain ⟨_,hh⟩ := cutoff_derivatives_zero chi z 0 (not_mem_tsupport_iff_eventuallyEq.mp hz)
    rw [hh j i,mul_zero]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=tsupport chi) hout]
  change ‖∫z in tsupport chi,newton epsilon z*hessian chi z j i‖≤
    (r^(-1:ℝ)*B)*(volume (tsupport chi)).toReal
  apply norm_setIntegral_le_of_norm_le_const hcc.measure_lt_top
  intro z _hz
  rw [Real.norm_eq_abs]
  by_cases hz : z∈ball (0:Spatial) r
  · have hnear : chi =ᶠ[𝓝 z] fun _=>1 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact ho w hw
    obtain ⟨_,hh⟩ := cutoff_derivatives_zero chi z 1 hnear
    rw [hh j i,mul_zero,abs_zero]
    positivity
  · have hn : r≤‖z‖ := by simpa only [mem_ball,dist_zero_right,not_lt] using hz
    have hn0 : z≠0 := by intro h; simp [h] at hn; linarith
    have hbound : |newton epsilon z|≤r^(-1:ℝ) :=
      (newton_bound epsilon z hn0).trans (Real.rpow_le_rpow_of_nonpos hr hn (by norm_num))
    rw [abs_mul]
    exact mul_le_mul hbound (hH z j i) (abs_nonneg _) (by positivity)

theorem scaled_cutoff_continuous (theta : Spatial→ℝ) (ht : Continuous theta)
    (lambda : ℝ) : Continuous (scaledCutoff theta lambda) :=
  ht.comp (continuous_const.smul continuous_id)

theorem scaled_cutoff_compact (theta : Spatial→ℝ) (ht : HasCompactSupport theta)
    (lambda : ℝ) (hl : lambda≠0) : HasCompactSupport (scaledCutoff theta lambda) :=
  ht.comp_smul (inv_ne_zero hl)

theorem scaled_mean_bound (theta : Spatial→ℝ)
    (ht : ContDiff ℝ (∞ : WithTop ℕ∞) theta) (htc : HasCompactSupport theta)
    (r : ℝ) (hr : 0<r) (hto : ∀z∈ball (0:Spatial) r,theta z=1) :
    ∃ C : ℝ,0≤C ∧ ∀epsilon lambda : ℝ,epsilon≠0→0<lambda→∀i j : Fin 3,
      Integrable (fun z=>scaledCutoff theta lambda z*hessian (newton epsilon) z i j) ∧
      |∫z,scaledCutoff theta lambda z*hessian (newton epsilon) z i j|≤C := by
  obtain ⟨C,hC,hCb⟩ := fixed_mean_bound theta ht htc r hr hto
  refine ⟨C,hC,?_⟩
  intro epsilon lambda he hl i j
  refine ⟨regularized_cutoff_integrable _ (scaled_cutoff_continuous theta ht.continuous lambda)
    (scaled_cutoff_compact theta htc lambda hl.ne') epsilon he i j,?_⟩
  rw [signed_mean_dilate theta epsilon lambda he hl i j]
  exact hCb (epsilon/lambda) (div_ne_zero he hl.ne') i j

end KWTruncatedNewton
