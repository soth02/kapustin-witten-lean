import Ball459
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace KWP7Ball459

noncomputable def scaleEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (hr : r ≠ 0) : E ≃L[ℝ] E :=
  { LinearEquiv.smulOfNeZero ℝ E r hr with
    continuous_toFun := continuous_const.smul continuous_id
    continuous_invFun := continuous_const.smul continuous_id }

theorem fderiv_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Space → F) (Q x : Space) (r : ℝ) (hr : r ≠ 0) :
    fderiv ℝ (fun z => f (Q + r • z)) x = r • fderiv ℝ f (Q + r • x) := by
  have h := (scaleEquiv Space r hr).comp_right_fderiv
    (f := fun z => f (Q + z)) (x := x)
  rw [fderiv_comp_add_left] at h
  calc
    _ = (fderiv ℝ f (Q + r • x)).comp (scaleEquiv Space r hr : Space →L[ℝ] Space) := h
    _ = _ := by
      apply ContinuousLinearMap.ext
      intro v
      change (fderiv ℝ f (Q + r • x)) (r • v) = r • (fderiv ℝ f (Q + r • x)) v
      exact map_smul _ _ _

theorem fderiv_smul_all {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Space → F) (x : Space) (r : ℝ) (hr : r ≠ 0) :
    fderiv ℝ (fun z => r • f z) x = r • fderiv ℝ f x := by
  have h := (scaleEquiv F r hr).comp_fderiv (f := f) (x := x)
  calc
    _ = (scaleEquiv F r hr : F →L[ℝ] F).comp (fderiv ℝ f x) := h
    _ = _ := by
      apply ContinuousLinearMap.ext
      intro v
      rfl

theorem lap_affine (f : Space → ℝ) (Q x : Space) (r : ℝ) (hr : r ≠ 0) :
    lap (fun z => f (Q + r • z)) x = r ^ 2 * lap f (Q + r • x) := by
  have h : fderiv ℝ (fun z => f (Q + r • z)) =
      fun z => r • fderiv ℝ f (Q + r • z) :=
    funext (fun z => fderiv_affine f Q z r hr)
  unfold lap
  rw [h, fderiv_smul_all (fun z => fderiv ℝ f (Q + r • z)) x r hr,
    fderiv_affine (fderiv ℝ f) Q x r hr]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  simp only [← Finset.mul_sum, pow_two, mul_assoc]

theorem norm_fderiv_affine (f : Space → ℝ) (Q : Space) (r : ℝ) (hr : 0 < r) :
    ‖fderiv ℝ (fun z => f (Q + r • z)) 0‖ = r * ‖fderiv ℝ f Q‖ := by
  rw [fderiv_affine f Q 0 r hr.ne']
  simp only [smul_zero, add_zero]
  have h := norm_smul r (fderiv ℝ f Q)
  simpa only [Real.norm_eq_abs, abs_of_pos hr] using h

theorem affine_mem_ball (Q x : Space) (r : ℝ) (hr : 0 < r)
    (hx : x ∈ Metric.closedBall (0 : Space) 1) : Q + r • x ∈ Metric.closedBall Q r := by
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  nlinarith

theorem ballData_affine (f : Space → ℝ) (Q : Space) (r M0 M2 : ℝ)
    (hr : 0 < r) (hd : BallData f Q r M0 M2) :
    BallData (fun z => f (Q + r • z)) 0 1 M0 (r ^ 2 * M2) := by
  rcases hd with ⟨U, hU, hBU, hf, hM0, hM2, hb0, hb2⟩
  have hs : ContDiff ℝ 2 (fun z : Space => Q + r • z) :=
    contDiff_const.add (contDiff_id.const_smul r)
  refine ⟨(fun z : Space => Q + r • z) ⁻¹' U, hU.preimage hs.continuous,
    ?_, hf.comp hs.contDiffOn (fun _ h => h), hM0, mul_nonneg (sq_nonneg r) hM2, ?_, ?_⟩
  · intro x hx
    exact hBU (affine_mem_ball Q x r hr hx)
  · intro x hx
    exact hb0 _ (affine_mem_ball Q x r hr hx)
  · intro x hx
    rw [lap_affine f Q x r hr.ne', abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left (hb2 _ (affine_mem_ball Q x r hr hx)) (sq_nonneg r)

theorem scaled_of_unit (h : P7BallProp) : P7ScaledProp := by
  intro f Q r M0 M2 hr hd
  have hh := h (fun z => f (Q + r • z)) M0 (r ^ 2 * M2)
    (ballData_affine f Q r M0 M2 hr hd)
  rw [norm_fderiv_affine f Q r hr] at hh
  simpa only [mul_assoc] using hh

theorem unit_of_scaled (h : P7ScaledProp) : P7BallProp := by
  intro f M0 M2 hd
  simpa using h f 0 1 M0 M2 (by norm_num) hd

theorem unit_iff_scaled : P7BallProp ↔ P7ScaledProp :=
  ⟨scaled_of_unit, unit_of_scaled⟩

theorem scaled_at_quarter (h : P7BallProp) (f : Space → ℝ) (Q : Space)
    (y M0 M2 : ℝ) (hy : 0 < y) (hd : BallData f Q (y / 4) M0 M2) :
    y * ‖fderiv ℝ f Q‖ / 4 ≤ 3 * M0 + (5 / 2) * ((y / 4) ^ 2 * M2) := by
  have hh := scaled_of_unit h f Q (y / 4) M0 M2 (by positivity) hd
  nlinarith [hh]

theorem quarter_poisson (h : P7BallProp) (f : Space → ℝ) (Q : Space)
    (y E M2 L : ℝ) (hy : 0 < y) (hd : BallData f Q (y / 4) E M2)
    (hL : (y / 4) ^ 2 * M2 ≤ L) :
    (y * ‖fderiv ℝ f Q‖) / 4 ≤ 3 * E + (5 / 2) * L := by
  have hh := scaled_at_quarter h f Q y E M2 hy hd
  linarith

end KWP7Ball459
