import Input1AxisJets
import Mathlib.Analysis.Calculus.ContDiff.RCLike
set_option autoImplicit false
noncomputable section
open Filter KWKerRealSourceBindCore717 Input1AxisJets
open scoped Topology ContDiff
namespace Input1PoleBound

theorem quadratic_at (W : Space → ℂ) (a : Space) (ha : 0 < a 2)
    (hs : ContDiffOn ℝ ∞ W {x : Space | 0 < x 2})
    (h0 : W a = 0) (h1 : fderiv ℝ W a = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in 𝓝 a, ‖W x‖ ≤ K * ‖x - a‖^2 := by
  have hopen : IsOpen {x : Space | 0 < x 2} := isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hreg := hs.contDiffAt (hopen.mem_nhds ha)
  have hder : ContDiffAt ℝ 1 (fderiv ℝ W) a := (hreg.fderiv_right (m := ∞) (by simp)).of_le (by norm_cast)
  obtain ⟨K, t, ht, hK⟩ := hder.exists_lipschitzOnWith
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (hopen.mem_nhds ha))
  refine ⟨K,K.coe_nonneg,?_⟩
  filter_upwards [Metric.ball_mem_nhds a hr] with x hx
  have ha0 : a ∈ Metric.ball a r := Metric.mem_ball_self hr
  have hseg := (convex_ball a r).segment_subset ha0 hx
  have hd (y : Space) (hy : y ∈ segment ℝ a x) : DifferentiableAt ℝ W y :=
    (hs.contDiffAt (hopen.mem_nhds (hball (hseg hy)).2)).differentiableAt (by simp)
  have hb (y : Space) (hy : y ∈ segment ℝ a x) : ‖fderiv ℝ W y‖ ≤ (K : ℝ) * ‖x-a‖ := by
    have H := hK.dist_le_mul _ (hball (hseg hy)).1 _ (hball ha0).1
    rw [h1,dist_zero_right,dist_eq_norm] at H
    exact H.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hy) K.coe_nonneg)
  have := (convex_segment a x).norm_image_sub_le_of_norm_fderiv_le hd hb
    (left_mem_segment ℝ a x) (right_mem_segment ℝ a x)
  simpa only [h0,sub_zero,pow_two,mul_assoc] using this

/-- Chordal distance to the regular pole is controlled by the horizontal coordinate
on the open upper sphere. This keeps the quotient estimate on its actual domain. -/
theorem chord (p : Sphere) (hp : p ∈ upper) : ‖p.val - sigma 2‖^2 ≤ 2 * ‖z p.val‖^2 := by
  have hh := congrArg (fun u : ℝ => u^2) (mem_sphere_zero_iff_norm.mp p.property)
  change ‖p.val‖^2 = (1:ℝ)^2 at hh
  rw [PiLp.norm_sq_eq_of_L2] at hh
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, one_pow] at hh
  have ht : 0 < p.val 2 := hp
  have ht1 : p.val 2 ≤ 1 := by nlinarith [sq_nonneg (p.val 0),sq_nonneg (p.val 1)]
  rw [PiLp.norm_sq_eq_of_L2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [z, Fin.sum_univ_three, sigma, EuclideanSpace.single_apply, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]

theorem quotient_bounded (W : Space → ℂ) (hs : ContDiffOn ℝ ∞ W {x : Space | 0 < x 2})
    (h0 : W (sigma 2) = 0) (h1 : fderiv ℝ W (sigma 2) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in 𝓝 (sigma 2), ∀ p : Sphere,
      x = p.val → p ∈ upper → ‖W x / (z x)^2‖ ≤ K := by
  have ha : 0 < (sigma 2) 2 := by simp [sigma]
  obtain ⟨K,hK,h⟩ := quadratic_at W (sigma 2) ha hs h0 h1
  refine ⟨K*2,by positivity,?_⟩
  filter_upwards [h] with x hx
  intro p he hp
  subst x
  by_cases hz : z p.val = 0
  · simp [hz, hK]
  · rw [norm_div,norm_pow,div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))]
    exact hx.trans ((mul_le_mul_of_nonneg_left (chord p hp) hK).trans_eq (by ring))

end Input1PoleBound
#print axioms Input1PoleBound.quotient_bounded
