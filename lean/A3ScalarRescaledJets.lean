import A3ScalarRemainderEquation
import A3ScalarRemainderSmooth
noncomputable section
namespace KWA3ScalarRescaledJets
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWActualRemainderJets KWTargetScalarResidualInput
open KWA3ScalarRescaleDefs KWA3ScalarRemainderEquation
open KWStaticKWDerivatives (HasCoordDeriv coordDeriv slice)
open Set Filter
open scoped Topology ContDiff

theorem transverse_smooth (p : Point) (h : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (transversePoint p h) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ 0))
  · exact contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ 1))
  · exact contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ 2))

theorem rescaled_smooth (d : Data) (hs : ScalarSmooth d) (p : Point)
    (Ω : Set Spatial) (hΩ : ∀ z∈Ω,transversePoint p (p 3) z∈ordinaryRegion d) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (rescaledRemainder d p) Ω := by
  intro z hz
  exact ((KWA3ScalarRemainderSmooth.scalar_remainder_smooth d hs _ (hΩ z hz)).comp z
    (transverse_smooth p (p 3)).contDiffAt).contDiffWithinAt

theorem transverse_update (p : Point) (h : ℝ) (z : Spatial) (i : Fin 3) (t : ℝ) :
    transversePoint p h (Function.update z i t)=
      Function.update (transversePoint p h z) i.succ (p i.succ+h*t) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [transversePoint,Function.update]

theorem transverse_slice_derivative (f : Point→ℝ) (p : Point) (h : ℝ)
    (z : Spatial) (i : Fin 3) (v : ℝ)
    (hf : HasCoordDeriv f (transversePoint p h z) i.succ v) :
    HasDerivAt (fun t=>f (transversePoint p h (Function.update z i t)))
      (h*v) (z i) := by
  have he : transversePoint p h z i.succ=p i.succ+h*z i := by
    fin_cases i <;> rfl
  have hg : HasDerivAt (fun t:ℝ=>p i.succ+h*t) h (z i) := by
    simpa using ((hasDerivAt_id (z i)).const_mul h).const_add (p i.succ)
  unfold HasCoordDeriv at hf
  rw [he] at hf
  have hh := hf.comp (z i) hg
  convert hh using 1
  · funext t
    rw [transverse_update]
    rfl
  · ring

theorem rescaled_gradient (d : Data) (hs : ScalarSmooth d) (p : Point) (z : Spatial)
    (hp : transversePoint p (p 3) z∈ordinaryRegion d) (i : Fin 3) :
    spatialDeriv (rescaledRemainder d p) z i=
      p 3*gradientError d (transversePoint p (p 3) z) i := by
  apply HasDerivAt.deriv
  apply transverse_slice_derivative
  have he := scalar_remainder_jets d hs _ hp.1 hp.2 i.succ
  simpa [KWStaticKWDerivatives.timeSpatial] using he

theorem rescaled_hessian (d : Data) (hs : ScalarSmooth d) (p : Point) (z : Spatial)
    (hp : transversePoint p (p 3) z∈ordinaryRegion d) (i j : Fin 3) :
    hessian (rescaledRemainder d p) z i j=
      (p 3)^2*hessianError d (transversePoint p (p 3) z) i j := by
  have ht : Tendsto (fun t=>transversePoint p (p 3) (Function.update z j t))
      (𝓝 (z j)) (𝓝 (transversePoint p (p 3) z)) := by
    have hc := (transverse_smooth p (p 3)).continuous.comp
      ((continuous_const (y:=z)).update j continuous_id)
    simpa [Function.comp_def] using (hc.continuousAt (x:=z j)).tendsto
  have hn := ((ordinaryRegion_open d).mem_nhds hp)
  have he : (fun t=>spatialDeriv (rescaledRemainder d p) (Function.update z j t) i)
      =ᶠ[𝓝 (z j)] (fun t=>p 3*gradientError d
        (transversePoint p (p 3) (Function.update z j t)) i) := by
    filter_upwards [ht hn] with t ht'
    exact rescaled_gradient d hs p _ ht' i
  change deriv (fun t=>spatialDeriv (rescaledRemainder d p) (Function.update z j t) i) (z j)=_
  rw [he.deriv_eq]
  have hd := (transverse_slice_derivative (fun q=>gradientError d q i) p (p 3) z j
    (hessianError d (transversePoint p (p 3) z) i j)
    (gradient_error_jets d hs _ hp.1 hp.2 i j)).const_mul (p 3)
  convert hd.deriv using 1
  ring

theorem rescaled_remainder_equation (d : Data) (hs : ScalarSmooth d) (hS1 : S1 d)
    (p : Point) (z : Spatial) (hy : p 3≠0)
    (hp : transversePoint p (p 3) z∈ordinaryRegion d) :
    laplacian (rescaledRemainder d p) z=
      (1-Real.exp (-2*rescaledRemainder d p z))/(1+z 2)^2 := by
  unfold laplacian
  rw [rescaled_hessian d hs p z hp 0 0,rescaled_hessian d hs p z hp 1 1,
    rescaled_hessian d hs p z hp 2 2]
  rw [←mul_add,←mul_add,hessian_trace_equation d hs hS1 _ hp]
  change (p 3)^2*((1-Real.exp (-2*rescaledRemainder d p z))/(p 3+p 3*z 2)^2)=_
  rw [show p 3+p 3*z 2=p 3*(1+z 2) by ring,mul_pow]
  rw [←mul_div_assoc]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hy)

end KWA3ScalarRescaledJets
