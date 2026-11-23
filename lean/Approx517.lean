import Norm517
import Residual512
set_option autoImplicit false
noncomputable section
namespace KWSmooth517
open KWCoordinateLaplacian MeasureTheory ContinuousLinearMap Metric Set
open scoped Convolution ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {mu : Measure Point} [mu.IsAddHaarMeasure]

theorem normed_error (phi : ContDiffBump (0 : Point)) (v : Point → F)
    (hv : AEStronglyMeasurable v mu) (x : Point) (eta : ℝ) (he : 0 ≤ eta)
    (hmod : ∀ y ∈ ball x phi.rOut, dist (v y) (v x) ≤ eta) :
    dist ((normed phi mu ⋆[lsmul ℝ ℝ, mu] v : Point → F) x) (v x) ≤ eta := by
  exact dist_convolution_le he (support_normed_eq phi).subset
    (nonneg_normed phi) (integral_normed phi) hv hmod

noncomputable def smoothValue (phi : ContDiffBump (0 : Point)) (v : Point → ℝ) : Point → ℝ :=
  normed phi mu ⋆[lsmul ℝ ℝ, mu] v

theorem smoothValue_smooth (phi : ContDiffBump (0 : Point)) (v : Point → ℝ)
    (hv : LocallyIntegrable v mu) : ContDiff ℝ ∞ (smoothValue (mu := mu) phi v) := by
  exact (hasCompactSupport_normed phi).contDiff_convolution_left
    (lsmul ℝ ℝ) (contDiff_normed phi) hv

theorem value_approximation_of_uniform (v : Point → ℝ) (hv : UniformContinuous v)
    (eta : ℝ) (he : 0 < eta) :
    ∃ w : Point → ℝ, ContDiff ℝ ∞ w ∧ ∀ x, ‖w x-v x‖ ≤ eta := by
  obtain ⟨delta, hd, hmod⟩ := Metric.uniformContinuous_iff.mp hv eta he
  let phi : ContDiffBump (0 : Point) := ⟨delta/2, delta, half_pos hd, half_lt_self hd⟩
  refine ⟨smoothValue (mu := (Measure.addHaar : Measure Point)) phi v,
    smoothValue_smooth phi v hv.continuous.locallyIntegrable, ?_⟩
  intro x
  exact normed_error phi v hv.continuous.aestronglyMeasurable x eta he.le
    (fun y hy => (hmod hy).le)

theorem value_approximation_on_compact (v : Point → ℝ) (hv : Continuous v)
    (K : Set Point) (hK : IsCompact K) (eta : ℝ) (he : 0 < eta) :
    ∃ w : Point → ℝ, ContDiff ℝ ∞ w ∧ ∀ x ∈ K, ‖w x-v x‖ ≤ eta := by
  have hu : UniformContinuousOn v (cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous hv.continuousOn
  obtain ⟨delta, hd, hmod⟩ := Metric.uniformContinuousOn_iff.mp hu eta he
  let r : ℝ := min 1 delta
  have hr : 0 < r := lt_min one_pos hd
  let phi : ContDiffBump (0 : Point) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨smoothValue (mu := (Measure.addHaar : Measure Point)) phi v,
    smoothValue_smooth phi v hv.locallyIntegrable, ?_⟩
  intro x hx
  apply normed_error phi v hv.aestronglyMeasurable x eta he.le
  intro y hy
  change dist y x < min 1 delta at hy
  exact (hmod y (mem_cthickening_of_dist_le _ x _ _ hx (lt_min_iff.mp hy).1.le)
    x (self_subset_cthickening _ hx) (lt_min_iff.mp hy).2).le
end KWSmooth517