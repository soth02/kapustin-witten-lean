import TruncatedNewtonMean

/-! Nested cutoffs turn the signed truncated mean into two fixed-scale means.
The uniform constant is chosen before the regularization and truncation radii. -/
set_option autoImplicit false
noncomputable section
namespace KWTruncatedNewton
open KWNewtonKernel MeasureTheory Set Metric
open KWA3ScalarRescaleDefs (hessian)
open scoped ContDiff

theorem nested_cutoffs (chi theta : Spatial→ℝ) (r R lambda : ℝ)
    (hl : 0<lambda) (hscale : lambda*R≤r)
    (hc : ∀z∈ball (0:Spatial) r,chi z=1)
    (ht : tsupport theta⊆ball (0:Spatial) R) (z : Spatial) :
    chi z*scaledCutoff theta lambda z=scaledCutoff theta lambda z := by
  by_cases hz : scaledCutoff theta lambda z=0
  · simp [hz]
  · have hmem : lambda⁻¹ • z∈tsupport theta := subset_tsupport _ hz
    have hnorm : ‖z‖/lambda<R := by
      have ht' := ht hmem
      simpa only [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_inv,abs_of_pos hl,div_eq_mul_inv,mul_comm] using ht'
    have hz' : z∈ball (0:Spatial) r := by
      rw [mem_ball,dist_zero_right]
      exact ((div_lt_iff₀ hl).mp hnorm).trans_le (by simpa [mul_comm] using hscale)
    rw [hc z hz',one_mul]

def truncatedKernel (epsilon : ℝ) (chi theta : Spatial→ℝ) (lambda : ℝ)
    (i j : Fin 3) (z : Spatial) : ℝ :=
  chi z*(1-scaledCutoff theta lambda z)*hessian (newton epsilon) z i j

theorem truncated_kernel_difference (epsilon : ℝ) (chi theta : Spatial→ℝ)
    (lambda : ℝ) (hnest : ∀z,chi z*scaledCutoff theta lambda z=scaledCutoff theta lambda z)
    (i j : Fin 3) :
    truncatedKernel epsilon chi theta lambda i j=
      fun z=>chi z*hessian (newton epsilon) z i j-
        scaledCutoff theta lambda z*hessian (newton epsilon) z i j := by
  funext z
  unfold truncatedKernel
  rw [mul_sub,mul_one,hnest]
  ring

theorem signed_truncated_mean (chi theta : Spatial→ℝ)
    (hc : Continuous chi) (hcc : HasCompactSupport chi)
    (ht : Continuous theta) (htc : HasCompactSupport theta)
    (epsilon lambda : ℝ) (he : epsilon≠0) (hl : 0<lambda)
    (hnest : ∀z,chi z*scaledCutoff theta lambda z=scaledCutoff theta lambda z)
    (i j : Fin 3) :
    Integrable (truncatedKernel epsilon chi theta lambda i j) ∧
    (∫z,truncatedKernel epsilon chi theta lambda i j z)=
      (∫z,chi z*hessian (newton epsilon) z i j)-
      ∫z,theta z*hessian (newton (epsilon/lambda)) z i j := by
  have hchi := regularized_cutoff_integrable chi hc hcc epsilon he i j
  have htheta := regularized_cutoff_integrable _ (scaled_cutoff_continuous theta ht lambda)
    (scaled_cutoff_compact theta htc lambda hl.ne') epsilon he i j
  rw [truncated_kernel_difference epsilon chi theta lambda hnest i j]
  exact ⟨hchi.sub htheta,by rw [integral_sub hchi htheta,signed_mean_dilate theta epsilon lambda he hl]⟩

theorem uniform_signed_truncated_bound (chi theta : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi)
    (ht : ContDiff ℝ (∞ : WithTop ℕ∞) theta) (htc : HasCompactSupport theta)
    (r R rtheta : ℝ) (hr : 0<r) (hrt : 0<rtheta)
    (hco : ∀z∈ball (0:Spatial) r,chi z=1)
    (hto : ∀z∈ball (0:Spatial) rtheta,theta z=1)
    (hts : tsupport theta⊆ball (0:Spatial) R) :
    ∃ C : ℝ,0≤C ∧ ∀epsilon lambda : ℝ,epsilon≠0→0<lambda→lambda*R≤r→∀i j : Fin 3,
      Integrable (truncatedKernel epsilon chi theta lambda i j) ∧
      |∫z,truncatedKernel epsilon chi theta lambda i j z|≤C := by
  obtain ⟨Cchi,hCchi,hchi⟩ := fixed_mean_bound chi hc hcc r hr hco
  obtain ⟨Ctheta,hCtheta,htheta⟩ := fixed_mean_bound theta ht htc rtheta hrt hto
  refine ⟨Cchi+Ctheta,add_nonneg hCchi hCtheta,?_⟩
  intro epsilon lambda he hl hscale i j
  obtain ⟨hint,heq⟩ := signed_truncated_mean chi theta hc.continuous hcc ht.continuous htc
    epsilon lambda he hl (nested_cutoffs chi theta r R lambda hl hscale hco hts) i j
  refine ⟨hint,?_⟩
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add (hchi epsilon he i j)
    (htheta (epsilon/lambda) (div_ne_zero he hl.ne') i j))

end KWTruncatedNewton
