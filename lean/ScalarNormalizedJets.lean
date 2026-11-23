import ScalarNormalizedValue
import ScalarNormalizedPotential

noncomputable section
namespace KWScalarNormalizedJets
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget
open KWA3ScalarRescaleDefs KWA3ScalarRescaledJets KWScalarNormalizedValue
open KWStaticKWReconstruction KWScalarCoordinateBridge
open KWStaticKWDerivatives (HasCoordDeriv coordDeriv slice)
open Set Filter
open scoped Topology ContDiff

theorem scalar_lift_smooth_at (d : Data) (hs : ScalarSmooth d)
    (p : Point) (hp : p ∈ halfSpace) : ContDiffAt ℝ (∞ : WithTop ℕ∞) (U d) p := by
  have ho : IsOpen scalarHalfSpace := isOpen_lt continuous_const continuous_snd.snd
  have ht := hs.contDiffAt (ho.mem_nhds (show spatialPoint p ∈ scalarHalfSpace from hp))
  exact ht.comp p ((contDiff_apply ℝ ℝ 1).prodMk
    ((contDiff_apply ℝ ℝ 2).prodMk (contDiff_apply ℝ ℝ 3))).contDiffAt

theorem has_coord_self {f : Point → ℝ} {p : Point}
    (hf : DifferentiableAt ℝ f p) (axis : Fin 4) :
    HasCoordDeriv f p axis (coordDeriv f p axis) := by
  have hfu : DifferentiableAt ℝ f (Function.update p axis (p axis)) := by simpa using hf
  exact (hfu.comp (p axis) (hasDerivAt_update p axis (p axis)).differentiableAt).hasDerivAt

theorem normalizedScalar_smooth (d : Data) (hs : ScalarSmooth d)
    (p : Point) (hp : p ∈ halfSpace) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (normalizedScalar d p)
      KWA3ScalarForcingHolder.scalarBall := by
  intro z hz
  have hq := (KWA3ScalarHeightBalls.transverse_height_bounds p hp z hz).1
  exact (((scalar_lift_smooth_at d hs _ hq).comp z
    (transverse_smooth p (p 3)).contDiffAt).sub contDiffAt_const).contDiffWithinAt

theorem normalizedScalar_gradient (d : Data) (hs : ScalarSmooth d)
    (p : Point) (z : Spatial) (hp : transversePoint p (p 3) z ∈ halfSpace)
    (i : Fin 3) :
    spatialDeriv (normalizedScalar d p) z i =
      p 3 * gradient (U d) i (transversePoint p (p 3) z) := by
  have he := transverse_slice_derivative (U d) p (p 3) z i
    (gradient (U d) i (transversePoint p (p 3) z))
    (has_coord_self ((scalar_lift_smooth_at d hs _ hp).differentiableAt (by simp)) i.succ)
  exact (he.sub_const (Real.log (p 3*distanceProduct d p))).deriv

theorem normalizedScalar_hessian (d : Data) (hs : ScalarSmooth d)
    (p : Point) (z : Spatial) (hp : transversePoint p (p 3) z ∈ halfSpace)
    (i j : Fin 3) :
    hessian (normalizedScalar d p) z i j = (p 3)^2 *
      coordDeriv (gradient (U d) i) (transversePoint p (p 3) z) j.succ := by
  have ht : Tendsto (fun t => transversePoint p (p 3) (Function.update z j t))
      (𝓝 (z j)) (𝓝 (transversePoint p (p 3) z)) := by
    have hc := (transverse_smooth p (p 3)).continuous.comp
      ((continuous_const (y:=z)).update j continuous_id)
    simpa [Function.comp_def] using (hc.continuousAt (x:=z j)).tendsto
  have hn := (isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hp
  have he : (fun t => spatialDeriv (normalizedScalar d p) (Function.update z j t) i)
      =ᶠ[𝓝 (z j)] (fun t => p 3 * gradient (U d) i
        (transversePoint p (p 3) (Function.update z j t))) := by
    filter_upwards [ht hn] with t ht'
    exact normalizedScalar_gradient d hs p _ ht' i
  change deriv _ (z j) = _
  rw [he.deriv_eq]
  have hg := KWTargetJointApproximation.gradient_smooth_at d hs _ hp i
  have hd := (transverse_slice_derivative (gradient (U d) i) p (p 3) z j
    (coordDeriv (gradient (U d) i) (transversePoint p (p 3) z) j.succ)
    (has_coord_self (hg.differentiableAt (by simp)) j.succ)).const_mul (p 3)
  convert hd.deriv using 1
  ring

theorem normalizedScalar_laplacian (d : Data) (hs : ScalarSmooth d)
    (p : Point) (z : Spatial) (hp : transversePoint p (p 3) z ∈ halfSpace) :
    KWA3ScalarRescaleDefs.laplacian (normalizedScalar d p) z =
      (p 3)^2 * KWStaticKWReconstruction.laplacian (U d)
        (transversePoint p (p 3) z) := by
  unfold KWA3ScalarRescaleDefs.laplacian KWStaticKWReconstruction.laplacian
  rw [normalizedScalar_hessian d hs p z hp 0 0,
    normalizedScalar_hessian d hs p z hp 1 1,normalizedScalar_hessian d hs p z hp 2 2]
  change (p 3)^2*coordDeriv (gradient (U d) 0) (transversePoint p (p 3) z) 1 +
    (p 3)^2*coordDeriv (gradient (U d) 1) (transversePoint p (p 3) z) 2 +
    (p 3)^2*coordDeriv (gradient (U d) 2) (transversePoint p (p 3) z) 3 = _
  ring

end KWScalarNormalizedJets
