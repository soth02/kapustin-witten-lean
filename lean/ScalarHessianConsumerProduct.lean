import ScalarHessianConsumerIBP

/-! Literal scalar product rules for the cutoff placed on the kernel. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarHessianConsumer
open KWA3ScalarRescaleDefs KWA3ScalarFirstJetLipschitz
open MeasureTheory Set
open scoped ContDiff

theorem derivative_mul (f g : Spatial→ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (z : Spatial) (i : Fin 3) :
    spatialDeriv (fun w=>f w*g w) z i=
      spatialDeriv f z i*g z+f z*spatialDeriv g z i := by
  rw [spatialDeriv_eq_fderiv ((hf.mul hg).differentiable (by simp) z),
    spatialDeriv_eq_fderiv (hf.differentiable (by simp) z),
    spatialDeriv_eq_fderiv (hg.differentiable (by simp) z),
    fderiv_mul (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem derivative_add (f g : Spatial→ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (z : Spatial) (i : Fin 3) :
    spatialDeriv (fun w=>f w+g w) z i=spatialDeriv f z i+spatialDeriv g z i := by
  rw [spatialDeriv_eq_fderiv ((hf.add hg).differentiable (by simp) z),
    spatialDeriv_eq_fderiv (hf.differentiable (by simp) z),
    spatialDeriv_eq_fderiv (hg.differentiable (by simp) z),
    fderiv_add (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  rfl

theorem hessian_mul (f g : Spatial→ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (z : Spatial) (i j : Fin 3) :
    hessian (fun w=>f w*g w) z i j = hessian f z i j*g z+
      spatialDeriv f z i*spatialDeriv g z j+
      spatialDeriv f z j*spatialDeriv g z i+f z*hessian g z i j := by
  unfold hessian
  simp_rw [derivative_mul f g hf hg]
  rw [derivative_add _ _ ((derivative_smooth f hf i).mul hg)
    (hf.mul (derivative_smooth g hg i))]
  rw [derivative_mul _ _ (derivative_smooth f hf i) hg,
    derivative_mul _ _ hf (derivative_smooth g hg i)]
  ring

def cutoffError (chi k : Spatial→ℝ) (z : Spatial) : ℝ :=
  2*(spatialDeriv chi z 0*spatialDeriv k z 0+
      spatialDeriv chi z 1*spatialDeriv k z 1+
      spatialDeriv chi z 2*spatialDeriv k z 2)+laplacian chi z*k z

theorem laplacian_mul (chi k : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi)
    (hk : ContDiff ℝ (∞ : WithTop ℕ∞) k) (z : Spatial) :
    laplacian (fun w=>chi w*k w) z=chi z*laplacian k z+cutoffError chi k z := by
  simp only [laplacian,hessian_mul chi k hc hk,cutoffError]
  ring

theorem laplacian_compact (f : Spatial→ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hc : HasCompactSupport f) :
    HasCompactSupport (laplacian f) :=
  (((derivative_compact _ (derivative_smooth f hf 0)
    (derivative_compact f hf hc 0) 0).add
    (derivative_compact _ (derivative_smooth f hf 1)
      (derivative_compact f hf hc 1) 1)).add
    (derivative_compact _ (derivative_smooth f hf 2)
      (derivative_compact f hf hc 2) 2))

theorem cutoff_error_compact (chi k : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi) :
    HasCompactSupport (cutoffError chi k) := by
  have hh (i : Fin 3) : HasCompactSupport
      (fun z=>spatialDeriv chi z i*spatialDeriv k z i) :=
    (derivative_compact chi hc hcc i).mono
      (by intro z hz he; exact hz (by simp [he]))
  have hl : HasCompactSupport (fun z=>laplacian chi z*k z) :=
    (laplacian_compact chi hc hcc).mono
      (by intro z hz he; exact hz (by simp [he]))
  have hs := ((hh 0).add (hh 1)).add (hh 2)
  have hs2 : HasCompactSupport (fun z=>2*(spatialDeriv chi z 0*spatialDeriv k z 0+
      spatialDeriv chi z 1*spatialDeriv k z 1+
      spatialDeriv chi z 2*spatialDeriv k z 2)) :=
    hs.mono (by
      intro z hz he
      apply hz
      simp only [Pi.add_apply] at he
      dsimp only
      rw [he,mul_zero])
  exact hs2.add hl

end KWScalarHessianConsumer
