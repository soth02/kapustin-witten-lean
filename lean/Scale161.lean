import First161

set_option autoImplicit false
noncomputable section
open KWP7Ball459 Filter Topology
namespace OpenGradient161

theorem affine_derivative_smul (f : Space → ℝ) (Q z : Space) (s : ℝ)
    (hf : DifferentiableAt ℝ f (Q + s • z)) :
    fderiv ℝ (fun x : Space => f (Q + s • x)) z =
      s • fderiv ℝ f (Q + s • z) := by
  rw [affine_derivative f Q z s hf]
  ext v
  simp

theorem affine_lap (f : Space → ℝ) (Q z : Space) (s : ℝ)
    (U : Set Space) (hU : IsOpen U) (hz : Q + s • z ∈ U)
    (hf : ContDiffOn ℝ 2 f U) :
    lap (fun x : Space => f (Q + s • x)) z = s ^ 2 * lap f (Q + s • z) := by
  let L : Space →L[ℝ] Space := s • ContinuousLinearMap.id ℝ Space
  have hL : HasFDerivAt (fun x : Space => Q + s • x) L z := by
    simpa [L] using (L.hasFDerivAt.const_add Q)
  have hfc : ContDiffAt ℝ 2 f (Q + s • z) := hf.contDiffAt (hU.mem_nhds hz)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) (Q + s • z) :=
    (hfc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun x : Space => f (Q + s • x)) =ᶠ[𝓝 z]
      (fun x : Space => s • fderiv ℝ f (Q + s • x)) := by
    have hm : ∀ᶠ x in 𝓝 z, Q + s • x ∈ U :=
      hL.continuousAt (hU.mem_nhds hz)
    filter_upwards [hm] with x hx
    exact affine_derivative_smul f Q x s
      ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))
  have hsecond := ((hfd.hasFDerivAt.comp z hL).const_smul s).fderiv
  simp only [Function.comp_apply] at hsecond
  have hsecond' := heq.fderiv_eq (𝕜 := ℝ)
  unfold lap
  rw [hsecond', hsecond]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    L, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end OpenGradient161
