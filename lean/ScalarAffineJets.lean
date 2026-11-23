import A3ScalarFirstJetLipschitz
import A3ScalarSchauder

set_option autoImplicit false
noncomputable section
namespace KWScalarAffineJets
open KWA3ScalarRescaleDefs KWA3ScalarFirstJetLipschitz Set Filter
open scoped ContDiff Topology

theorem spatialDeriv_smoothOn (Ω : Set Spatial) (hΩ : IsOpen Ω) (f : Spatial → ℝ)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f Ω) (i : Fin 3) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z=>spatialDeriv f z i) Ω := by
  have hdf := hf.fderiv_of_isOpen hΩ (by simp : (∞ : WithTop ℕ∞)+1≤∞)
  apply (hdf.clm_apply contDiffOn_const).congr
  intro z hz
  exact spatialDeriv_eq_fderiv ((hf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)) i

theorem gradient_smoothOn (Ω : Set Spatial) (hΩ : IsOpen Ω) (f : Spatial → ℝ)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f Ω) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z i=>spatialDeriv f z i) Ω :=
  contDiffOn_pi.mpr (fun i=>spatialDeriv_smoothOn Ω hΩ f hf i)

theorem affine_smooth (a : Spatial) (r : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Spatial=>a+r • z) :=
  contDiff_const.add (contDiff_const.smul contDiff_id)

theorem affine_update (a z : Spatial) (r t : ℝ) (i : Fin 3) :
    a+r • Function.update z i t=Function.update (a+r • z) i (a i+r*t) := by
  ext j
  by_cases hj : j=i
  · subst j; simp
  · simp [Function.update_of_ne hj,Pi.add_apply,Pi.smul_apply]

theorem affine_partial (f : Spatial → ℝ) (a : Spatial) (r : ℝ) (z : Spatial)
    (hf : DifferentiableAt ℝ f (a+r • z)) (i : Fin 3) :
    spatialDeriv (fun w=>f (a+r • w)) z i=r*spatialDeriv f (a+r • z) i := by
  have hf' : HasFDerivAt f (fderiv ℝ f (a+r • z))
      (Function.update (a+r • z) i (a i+r*z i)) := by
    have hv : a i+r*z i=(a+r • z) i := rfl
    rw [hv, Function.update_eq_self]
    exact hf.hasFDerivAt
  have h := hf'.comp_hasDerivAt (a i+r*z i)
    (hasDerivAt_update (a+r • z) i (a i+r*z i))
  have h' := h.comp (z i) (((hasDerivAt_id (z i)).const_mul r).const_add (a i))
  rw [spatialDeriv_eq_fderiv hf i]
  convert h'.deriv using 1
  · unfold spatialDeriv
    congr 1
    funext t
    change f (a+r • Function.update z i t)=f (Function.update (a+r • z) i (a i+r*t))
    rw [affine_update]
  · ring

theorem affine_gradient (f : Spatial → ℝ) (a : Spatial) (r : ℝ) (z : Spatial)
    (hf : DifferentiableAt ℝ f (a+r • z)) :
    (fun i=>spatialDeriv (fun w=>f (a+r • w)) z i)=r • (fun i=>spatialDeriv f (a+r • z) i) := by
  ext i
  exact affine_partial f a r z hf i

theorem affine_hessian (Ω : Set Spatial) (hΩ : IsOpen Ω) (f : Spatial → ℝ)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f Ω) (a : Spatial) (r : ℝ)
    (z : Spatial) (hz : a+r • z∈Ω) (i j : Fin 3) :
    hessian (fun w=>f (a+r • w)) z i j=r^2*hessian f (a+r • z) i j := by
  have ht : Tendsto (fun t : ℝ=>a+r • Function.update z j t) (𝓝 (z j)) (𝓝 (a+r • z)) := by
    have hc := (affine_smooth a r).continuous.comp
      ((continuous_const (y:=z)).update j continuous_id)
    simpa using (hc.continuousAt (x:=z j)).tendsto
  have he : (fun t=>spatialDeriv (fun w=>f (a+r • w)) (Function.update z j t) i)
      =ᶠ[𝓝 (z j)] (fun t=>r*spatialDeriv f (a+r • Function.update z j t) i) := by
    filter_upwards [ht (hΩ.mem_nhds hz)] with t ht'
    exact affine_partial f a r _ ((hf.contDiffAt (hΩ.mem_nhds ht')).differentiableAt (by simp)) i
  change deriv _ (z j)=_
  rw [he.deriv_eq]
  have hg := (spatialDeriv_smoothOn Ω hΩ f hf i).contDiffAt (hΩ.mem_nhds hz)
  have ha := affine_partial (fun w=>spatialDeriv f w i) a r z
    (hg.differentiableAt (by simp)) j
  have hdiff : DifferentiableAt ℝ (fun t=>spatialDeriv f (a+r • Function.update z j t) i) (z j) := by
    have hi := ((affine_smooth a r).differentiable (by simp) (Function.update z j (z j))).comp (z j)
      (hasDerivAt_update z j (z j)).differentiableAt
    have hg' : DifferentiableAt ℝ (fun w=>spatialDeriv f w i)
        (a+r • Function.update z j (z j)) := by simpa using hg.differentiableAt (by simp)
    exact hg'.comp (z j) hi
  rw [deriv_const_mul r hdiff]
  change r*spatialDeriv (fun w=>spatialDeriv f (a+r • w) i) z j=_
  rw [ha]
  change r*(r*hessian f (a+r • z) i j)=_
  ring

theorem affine_laplacian (Ω : Set Spatial) (hΩ : IsOpen Ω) (f : Spatial → ℝ)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f Ω) (a : Spatial) (r : ℝ)
    (z : Spatial) (hz : a+r • z∈Ω) :
    laplacian (fun w=>f (a+r • w)) z=r^2*laplacian f (a+r • z) := by
  simp only [laplacian,affine_hessian Ω hΩ f hf a r z hz]
  ring

end KWScalarAffineJets
