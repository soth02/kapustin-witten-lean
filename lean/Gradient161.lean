import Scale161
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
noncomputable section
open KWP7Ball459
namespace OpenGradient161

theorem smaller_radius (f : Space → ℝ) (Q : Space) (r M s : ℝ)
    (hs : 0 < s) (hsr : s < r) (hM : 0 ≤ M)
    (hf : ContDiffOn ℝ 2 f (Metric.ball Q r))
    (hlap : ∀ x ∈ Metric.ball Q r, lap f x = 0)
    (hb : ∀ x ∈ Metric.ball Q r, |f x| ≤ M) :
    s * ‖fderiv ℝ f Q‖ ≤ 3 * M := by
  have hc : ContDiff ℝ 2 (fun x : Space => Q + s • x) :=
    contDiff_const.add (contDiff_id.const_smul s)
  have hmap : Set.MapsTo (fun x : Space => Q + s • x)
      (Metric.closedBall (0 : Space) 1) (Metric.ball Q r) :=
    fun z hz => affine_closed_unit Q s r hs hsr z hz
  have hmap' : Set.MapsTo (fun x : Space => Q + s • x)
      (Metric.ball (0 : Space) 1) (Metric.ball Q r) :=
    fun z hz => hmap (Metric.ball_subset_closedBall hz)
  have hH : HarmonicBall (fun x : Space => f (Q + s • x)) := by
    refine ⟨hf.continuousOn.comp hc.continuous.continuousOn hmap,
      hf.comp hc.contDiffOn hmap', ?_⟩
    intro z hz
    rw [affine_lap f Q z s _ Metric.isOpen_ball (hmap' hz) hf, hlap _ (hmap' hz)]
    simp
  have hg := accepted_gradient _ M hM hH (fun z hz => hb _ (hmap hz))
  have hd : DifferentiableAt ℝ f (Q + s • (0 : Space)) := by
    apply (hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hmap (by simp)))).differentiableAt
    norm_num
  rw [affine_derivative_smul f Q 0 s hd] at hg
  simp only [smul_zero, add_zero] at hg
  have hn : ‖s • fderiv ℝ f Q‖ = ‖s‖ * ‖fderiv ℝ f Q‖ :=
    norm_smul s (fderiv ℝ f Q)
  rw [hn, Real.norm_eq_abs, abs_of_pos hs] at hg
  exact hg

theorem radius_limit (D B r : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B) (hr : 0 < r)
    (h : ∀ s : ℝ, 0 < s → s < r → s * D ≤ B) : r * D ≤ B := by
  by_contra hn
  have hbad : B < r * D := lt_of_not_ge hn
  have hDp : 0 < D := by nlinarith
  have hBr : B / D < r := (div_lt_iff₀ hDp).2 (by nlinarith)
  have hB0 : 0 ≤ B / D := div_nonneg hB hD
  have ht := h ((r + B / D) / 2) (by linarith) (by linarith)
  have hBD : B / D * D = B := div_mul_cancel₀ B (ne_of_gt hDp)
  nlinarith

theorem open_ball_gradient (f : Space → ℝ) (Q : Space) (r M : ℝ)
    (hr : 0 < r) (hM : 0 ≤ M)
    (hf : ContDiffOn ℝ 2 f (Metric.ball Q r))
    (hlap : ∀ x ∈ Metric.ball Q r, lap f x = 0)
    (hb : ∀ x ∈ Metric.ball Q r, |f x| ≤ M) :
    ‖fderiv ℝ f Q‖ ≤ 3 * M / r := by
  apply (le_div_iff₀ hr).2
  have h := radius_limit ‖fderiv ℝ f Q‖ (3 * M) r (norm_nonneg _)
    (by positivity) hr (fun s hs hsr => smaller_radius f Q r M s hs hsr hM hf hlap hb)
  nlinarith

theorem half_radius_open_containment (c q : Space) (a : ℝ)
    (hq : dist q c ≤ a / 2) : Metric.ball q (a / 2) ⊆ Metric.ball c a := by
  intro z hz
  have hz' : dist z q < a / 2 := hz
  have ht := dist_triangle z q c
  change dist z c < a
  linarith

end OpenGradient161
