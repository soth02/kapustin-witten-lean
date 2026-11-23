import ScalarHessianConsumerCommutation

/-! The regularized identity puts every cutoff derivative on the kernel.
No bound on the unknown scalar gradient is an input. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarHessianConsumer
open KWA3ScalarRescaleDefs KWA3ScalarFirstJetLipschitz MeasureTheory Set
open scoped ContDiff

theorem derivative_neg (f : Spatial→ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (z : Spatial) (i : Fin 3) :
    spatialDeriv (fun w=>-f w) z i= -spatialDeriv f z i := by
  rw [spatialDeriv_eq_fderiv (hf.neg.differentiable (by simp) z),
    spatialDeriv_eq_fderiv (hf.differentiable (by simp) z),
    fderiv_neg]
  rfl

theorem hessian_neg (f : Spatial→ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (z : Spatial) (i j : Fin 3) :
    hessian (fun w=>-f w) z i j= -hessian f z i j := by
  unfold hessian
  simp_rw [derivative_neg f hf]
  exact derivative_neg _ (derivative_smooth f hf i) z j

theorem cutoff_error_smooth (chi k : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi)
    (hk : ContDiff ℝ (∞ : WithTop ℕ∞) k) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (cutoffError chi k) := by
  have h (i : Fin 3) := (derivative_smooth chi hc i).mul (derivative_smooth k hk i)
  exact (contDiff_const.mul (((h 0).add (h 1)).add (h 2))).add ((laplacian_smooth chi hc).mul hk)

theorem regularized_identity (N rho chi f : Spatial→ℝ)
    (hN : ContDiff ℝ (∞ : WithTop ℕ∞) N)
    (hrho : ContDiff ℝ (∞ : WithTop ℕ∞) rho)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hcc : HasCompactSupport chi)
    (hPDE : laplacian N=fun z=>-rho z) (i j : Fin 3) :
    (∫z,chi z*hessian N z i j*laplacian f z)=
      -(∫z,rho z*hessian (fun w=>chi w*f w) z j i)+
      ∫z,f z*cutoffError chi (fun w=>hessian N w i j) z := by
  let k : Spatial→ℝ := fun z=>hessian N z i j
  have hk : ContDiff ℝ (∞ : WithTop ℕ∞) k :=
    derivative_smooth _ (derivative_smooth N hN i) j
  have hck : HasCompactSupport (fun z=>chi z*k z) :=
    hcc.mono (by intro z hz he; exact hz (by simp [he]))
  have hcf : HasCompactSupport (fun z=>chi z*f z) :=
    hcc.mono (by intro z hz he; exact hz (by simp [he]))
  have he : ∀z,laplacian k z= -hessian rho z i j := by
    intro z
    have hh := congrFun (laplacian_hessian N hN i j) z
    rw [hPDE,hessian_neg rho hrho] at hh
    exact hh
  have hbody : Integrable (fun z=>f z*(chi z*laplacian k z)) := by
    have hi := compact_product_integrable (fun z=>f z*laplacian k z) chi
      (hf.continuous.mul (laplacian_smooth k hk).continuous) hc.continuous hcc
    convert hi using 1
    funext z
    ring
  have herr : Integrable (fun z=>f z*cutoffError chi k z) :=
    compact_product_integrable _ _ hf.continuous
      (cutoff_error_smooth chi k hc hk).continuous (cutoff_error_compact chi k hc hcc)
  have hd : (∫z,f z*(chi z*laplacian k z))=
      -(∫z,rho z*hessian (fun w=>chi w*f w) z j i) := by
    have ht := integral_mul_hessian rho (fun w=>chi w*f w) hrho (hc.mul hf) hcf j i
    calc
      _ = -(∫z,hessian rho z i j*(chi z*f z)) := by
        rw [←integral_neg]
        apply integral_congr_ae
        filter_upwards [] with z
        rw [he z]
        ring
      _ = _ := congrArg Neg.neg ht.symm
  have hg := integral_mul_laplacian f (fun z=>chi z*k z) hf (hc.mul hk) hck
  have hexpand : (∫z,f z*laplacian (fun w=>chi w*k w) z)=
      (∫z,f z*(chi z*laplacian k z))+(∫z,f z*cutoffError chi k z) := by
    calc
      _ = ∫z,(f z*(chi z*laplacian k z)+f z*cutoffError chi k z) := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [laplacian_mul chi k hc hk]
        ring
      _ = _ := integral_add hbody herr
  rw [hexpand,hd] at hg
  calc
    _ = ∫z,laplacian f z*(chi z*k z) := by
      apply integral_congr_ae
      filter_upwards [] with z
      dsimp [k]
      ring
    _ = _ := hg.symm

end KWScalarHessianConsumer
