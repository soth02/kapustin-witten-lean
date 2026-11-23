import Axis647

set_option autoImplicit false
noncomputable section
open KWP7Ball459
namespace OpenGradient161

theorem accepted_gradient : HarmonicGradientProp := KWCH647.harmonicGradient_proof

theorem affine_closed_unit (Q : Space) (s r : ℝ) (hs : 0 < s) (hsr : s < r)
    (z : Space) (hz : z ∈ Metric.closedBall (0 : Space) 1) :
    Q + s • z ∈ Metric.ball Q r := by
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  have hdist : dist (Q + s • z) Q = s * ‖z‖ := by
    simp [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  rw [Metric.mem_ball, hdist]
  exact (mul_le_mul_of_nonneg_left hz' hs.le).trans_lt (by simpa using hsr)

theorem affine_derivative (f : Space → ℝ) (Q z : Space) (s : ℝ)
    (hf : DifferentiableAt ℝ f (Q + s • z)) :
    fderiv ℝ (fun x : Space => f (Q + s • x)) z =
      (fderiv ℝ f (Q + s • z)).comp (s • ContinuousLinearMap.id ℝ Space) := by
  let L : Space →L[ℝ] Space := s • ContinuousLinearMap.id ℝ Space
  have hL : HasFDerivAt (fun x : Space => Q + s • x) L z := by
    simpa [L] using (L.hasFDerivAt.const_add Q)
  exact (hf.hasFDerivAt.comp z hL).fderiv

end OpenGradient161
