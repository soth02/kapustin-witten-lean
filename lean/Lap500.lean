import Transport500
set_option autoImplicit false
noncomputable section
namespace KWTransport500
open KWP3493 KWP7Ball459 KWMinimumTarget KWTargetApproximation
open scoped Topology
theorem second_along_line_space (f : Space → ℝ) (e : ℝ → Space) (v : Space) (t0 : ℝ)
    (he : ∀ t, HasDerivAt e v t) (hf : ContDiffAt ℝ 2 f (e t0)) :
    deriv (deriv (fun t => f (e t))) t0 = fderiv ℝ (fderiv ℝ f) (e t0) v v := by
  have hev : ∀ᶠ y in 𝓝 (e t0), ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hev' : ∀ᶠ t in 𝓝 t0, ContDiffAt ℝ 2 f (e t) :=
    ((he t0).continuousAt.tendsto).eventually hev
  have heq : deriv (fun t => f (e t)) =ᶠ[𝓝 t0] fun t => fderiv ℝ f (e t) v := by
    filter_upwards [hev'] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (he t)).deriv
  have hd1 : ContDiffAt ℝ 1 (fderiv ℝ f) (e t0) := hf.fderiv_right (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (e t0)) (e t0) :=
    (hd1.differentiableAt (by norm_num)).hasFDerivAt
  have hc : HasDerivAt (fun t => fderiv ℝ f (e t)) (fderiv ℝ (fderiv ℝ f) (e t0) v) t0 :=
    hD.comp_hasDerivAt t0 (he t0)
  have hcv : HasDerivAt (fun t => fderiv ℝ f (e t) v) (fderiv ℝ (fderiv ℝ f) (e t0) v v) t0 := by
    have := hc.clm_apply (hasDerivAt_const t0 v)
    simpa using this
  rw [heq.deriv_eq]
  exact hcv.deriv

theorem line_axis (q : Space) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => q + (s - q i) • axis i) (axis i) t := by
  simpa using (hasDerivAt_const t q).add
    (((hasDerivAt_id t).sub_const (q i)).smul_const (axis i))

theorem lap_axis (d : Data) (hS : ScalarSmooth d) (q : Space) (hq : 0 < q 2)
    (i : Fin 3) :
    fderiv ℝ (fderiv ℝ (diffE d)) q (axis i) (axis i) =
      deriv (deriv (fun t => diffE d (q + (t - q i) • axis i))) (q i) := by
  have hf : ContDiffAt ℝ 2 (diffE d) q :=
    (diff_C2 d hS (point q) hq).comp q pointCLM.contDiff.contDiffAt
  have h := second_along_line_space (diffE d) _ (axis i) (q i) (line_axis q i)
    (by simpa using hf)
  simpa using h.symm

theorem lap_transport (d : Data) (hS : ScalarSmooth d) (q : Space) (hq : 0 < q 2) :
    lap (diffE d) q = KWCoordinateLaplacian.laplacian (KWEP2479.diff d) (point q) := by
  unfold lap
  simp_rw [lap_axis d hS q hq]
  rw [Fin.sum_univ_three]
  unfold KWCoordinateLaplacian.laplacian KWCoordinateLaplacian.xSlice
    KWCoordinateLaplacian.wSlice KWCoordinateLaplacian.ySlice
  congr 2 <;> congr 1 <;> funext t <;>
    simp [diffE, point, axis, EuclideanSpace.single_apply]
end KWTransport500
