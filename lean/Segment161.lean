import Gradient161
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section
open KWP7Ball459
namespace OpenGradient161

theorem plane_projection (c X : Space) (hc : c 2 = 0) :
    ‖(X - X 2 • axis 2) - c‖ ≤ ‖X - c‖ := by
  have hp : ((X - X 2 • axis 2) - c) 2 = 0 := by
    simp [KWCH647.axis_apply, hc]
  have hid : (X - X 2 • axis 2 - c) + X 2 • axis 2 = X - c := by abel
  have hs := KWCH647.norm_sq_chord 2 (X - X 2 • axis 2 - c) hp (X 2)
  rw [hid] at hs
  nlinarith [norm_nonneg (X - X 2 • axis 2 - c), norm_nonneg (X - c), sq_nonneg (X 2)]

theorem closed_half_radius (h : Space → ℝ) (c : Space) (a A : ℝ)
    (ha : 0 < a) (hA : 0 ≤ A) (hc : c 2 = 0)
    (hreg : ContDiffOn ℝ 2 h (Metric.ball c a))
    (hlap : ∀ x ∈ Metric.ball c a, lap h x = 0)
    (hbound : ∀ x ∈ Metric.ball c a, |h x| ≤ A)
    (hplane : ∀ x ∈ Metric.ball c a, x 2 = 0 → h x = 0)
    (hnonneg : ∀ x ∈ Metric.ball c a, 0 < x 2 → 0 ≤ h x)
    (X : Space) (hy : 0 ≤ X 2) (hX : ‖X - c‖ ≤ a / 2) :
    0 ≤ h X ∧ h X ≤ 6 * A * X 2 / a ∧
      6 * A * X 2 / a ≤ 6 * A * ‖X - c‖ / a := by
  let Y : Space := X - X 2 • axis 2
  have hY0 : Y 2 = 0 := by simp [Y, KWCH647.axis_apply]
  have hY : ‖Y - c‖ ≤ a / 2 := (plane_projection c X hc).trans hX
  have hinside : ∀ q ∈ Metric.closedBall c (a / 2), q ∈ Metric.ball c a := by
    intro q hq
    have hd : dist q c ≤ a / 2 := hq
    change dist q c < a
    linarith
  have hdiff : ∀ q ∈ Metric.closedBall c (a / 2), DifferentiableAt ℝ h q := by
    intro q hq
    exact (hreg.contDiffAt (Metric.isOpen_ball.mem_nhds (hinside q hq))).differentiableAt
      (by norm_num)
  have hgrad : ∀ q ∈ Metric.closedBall c (a / 2), ‖fderiv ℝ h q‖ ≤ 6 * A / a := by
    intro q hq
    have hsub := half_radius_open_containment c q a hq
    have hg := open_ball_gradient h q (a / 2) A (by linarith) hA
      (hreg.mono hsub) (fun z hz => hlap z (hsub hz)) (fun z hz => hbound z (hsub hz))
    convert hg using 1 <;> ring
  have hXm : X ∈ Metric.closedBall c (a / 2) := by simpa [dist_eq_norm] using hX
  have hYm : Y ∈ Metric.closedBall c (a / 2) := by simpa [dist_eq_norm] using hY
  have hYval : h Y = 0 := hplane Y (hinside Y hYm) hY0
  have hnorm : ‖X - Y‖ = X 2 := by
    simp [Y, norm_smul, KWCH647.norm_axis, Real.norm_eq_abs, abs_of_nonneg hy]
  have hmv := (convex_closedBall c (a / 2)).norm_image_sub_le_of_norm_fderiv_le
    hdiff hgrad hYm hXm
  rw [hYval, sub_zero, hnorm, Real.norm_eq_abs] at hmv
  have hyR : X 2 ≤ ‖X - c‖ := by
    have hp := PiLp.norm_apply_le (X - c) (2 : Fin 3)
    simpa [hc, Real.norm_eq_abs, abs_of_nonneg hy] using hp
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hy with heq | hpos
    · rw [hplane X (hinside X hXm) heq.symm]
    · exact hnonneg X (hinside X hXm) hpos
  · have habs := le_abs_self (h X)
    calc h X ≤ |h X| := habs
         _ ≤ (6 * A / a) * X 2 := hmv
         _ = 6 * A * X 2 / a := by ring
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hyR (by positivity)) ha.le

end OpenGradient161
