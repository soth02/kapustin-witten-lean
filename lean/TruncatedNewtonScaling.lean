import NewtonKernelDilation
import NewtonMassScale

/-! Actual degree minus three Hessian dilation, including the dimension-three
volume change. No cancellation identity is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KWTruncatedNewton
open KWNewtonKernel MeasureTheory
open KWA3ScalarRescaleDefs (hessian)

theorem actual_hessian_dilate (epsilon lambda : ℝ) (he : epsilon≠0)
    (hl : 0<lambda) (x : Spatial) (i j : Fin 3) :
    hessian (newton epsilon) (lambda • x) i j=
      hessian (newton (epsilon/lambda)) x i j/lambda^3 := by
  have hq := denominator_pos_regularized (epsilon/lambda) (div_ne_zero he hl.ne') x
  have h := KWNewtonKernel.actual_hessian_dilate lambda (epsilon/lambda) hl x hq i j
  have heq : lambda*(epsilon/lambda)=epsilon := by field_simp
  have hp : lambda^(-3:ℝ)=(lambda^3)⁻¹ := by
    rw [Real.rpow_neg hl.le]
    exact congrArg Inv.inv (Real.rpow_natCast lambda 3)
  rw [heq,hp] at h
  simpa only [div_eq_mul_inv,mul_comm] using h

def scaledCutoff (theta : Spatial→ℝ) (lambda : ℝ) (x : Spatial) : ℝ :=
  theta (lambda⁻¹ • x)

theorem scaled_cutoff_at_dilate (theta : Spatial→ℝ) (lambda : ℝ)
    (hl : lambda≠0) (x : Spatial) : scaledCutoff theta lambda (lambda • x)=theta x := by
  simp [scaledCutoff,smul_smul,hl]

theorem signed_mean_dilate (theta : Spatial→ℝ) (epsilon lambda : ℝ)
    (he : epsilon≠0) (hl : 0<lambda) (i j : Fin 3) :
    (∫x:Spatial,scaledCutoff theta lambda x*hessian (newton epsilon) x i j)=
      ∫x:Spatial,theta x*hessian (newton (epsilon/lambda)) x i j := by
  let f : Spatial→ℝ := fun x=>scaledCutoff theta lambda x*hessian (newton epsilon) x i j
  have hs := Measure.integral_comp_smul_of_nonneg volume f lambda (hR:=hl.le)
  have hn : Module.finrank ℝ Spatial=3 := by simp
  rw [hn,smul_eq_mul] at hs
  have hf : (fun x:Spatial=>f (lambda • x))=
      fun x=>(theta x*hessian (newton (epsilon/lambda)) x i j)/lambda^3 := by
    funext x
    dsimp [f]
    rw [scaled_cutoff_at_dilate theta lambda hl.ne',actual_hessian_dilate epsilon lambda he hl]
    ring
  rw [hf,integral_div] at hs
  field_simp at hs
  exact hs.symm

end KWTruncatedNewton
