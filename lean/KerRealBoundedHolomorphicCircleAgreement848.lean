import KerRealCircleFillSmooth845
import Mathlib.Analysis.Complex.RemovableSingularity
set_option autoImplicit false
noncomputable section
open Set Metric
open scoped Topology ContDiff
namespace KerRealBoundedHolomorphicCircleAgreement848

/-- Literal parameterization seam; no analytic hypothesis is needed. -/
theorem circleFill_eq_cauchy (R : ℝ) (H : ℂ × ℝ → ℂ) (a : ℂ) (t : ℝ) :
    KerRealCircleFillSmooth845.circleFill R H (a, t) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        circleIntegral (fun z => (z - a)⁻¹ • H (z, t)) 0 R := by
  unfold KerRealCircleFillSmooth845.circleFill circleIntegral
  simp only [smul_eq_mul, deriv_circleMap, circleMap_zero]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  ring

/-- Cauchy's formula on the smaller closed disc. -/
theorem circleFill_eq_extension
    (R : ℝ) (hR : 0 < R) (H : ℂ × ℝ → ℂ) (t : ℝ) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (ball 0 (2 * R)))
    (hcircle : ∀ z ∈ sphere (0 : ℂ) R, H (z, t) = g z)
    (a : ℂ) (ha : ‖a‖ < R) :
    KerRealCircleFillSmooth845.circleFill R H (a, t) = g a := by
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 (2 * R) := by
    intro z hz
    rw [mem_ball, dist_zero_right]
    have hz' : ‖z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hz
    linarith
  rw [circleFill_eq_cauchy]
  have heq : circleIntegral (fun z => (z - a)⁻¹ • H (z, t)) 0 R =
      circleIntegral (fun z => (z - a)⁻¹ • g z) 0 R :=
    circleIntegral.integral_congr hR.le (fun z hz => by rw [hcircle z hz])
  rw [heq]
  apply Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (s := (∅ : Set ℂ)) Set.countable_empty
  · simpa only [mem_ball, dist_zero_right] using ha
  · exact hg.continuousOn.mono hsub
  · intro z hz
    exact hg.differentiableAt (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hz.1)))

theorem circleFill_agrees_and_holomorphic
    (R : ℝ) (hR : 0 < R) (J : Set ℝ) (hJ : IsOpen J)
    (H : ℂ × ℝ → ℂ)
    (hSmooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) H
      {u | u.1 ≠ 0 ∧ ‖u.1‖ < 2 * R ∧ u.2 ∈ J})
    (hHol : ∀ t ∈ J, DifferentiableOn ℂ (fun a => H (a, t))
      (Metric.ball 0 (2 * R) \ {0}))
    (hBound : ∀ t ∈ J, BddAbove
      ((norm ∘ (fun a : ℂ => H (a, t))) '' (Metric.ball 0 (2 * R) \ {0}))) :
    (∀ a t, ‖a‖ < R → a ≠ 0 → t ∈ J →
      KerRealCircleFillSmooth845.circleFill R H (a, t) = H (a, t)) ∧
    ∀ t ∈ J, DifferentiableOn ℂ
      (fun a => KerRealCircleFillSmooth845.circleFill R H (a, t))
      (Metric.ball 0 R) := by
  have hslices : ∀ t ∈ J, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (ball 0 (2 * R)) ∧
      (∀ a, a ≠ 0 → g a = H (a, t)) ∧
      (∀ a, ‖a‖ < R → KerRealCircleFillSmooth845.circleFill R H (a, t) = g a) := by
    intro t ht
    let g := Function.update (fun a => H (a, t)) 0
      (limUnder (nhdsWithin 0 {0}ᶜ) (fun a => H (a, t)))
    have hg : DifferentiableOn ℂ g (ball 0 (2 * R)) :=
      Complex.differentiableOn_update_limUnder_of_bddAbove
        (ball_mem_nhds (0 : ℂ) (by linarith)) (hHol t ht) (hBound t ht)
    have hoff : ∀ a, a ≠ 0 → g a = H (a, t) := by
      intro a ha
      exact Function.update_of_ne ha _ _
    refine ⟨g, hg, hoff, ?_⟩
    intro a ha
    apply circleFill_eq_extension R hR H t g hg _ a ha
    intro z hz
    apply (hoff z _).symm
    have hz' : ‖z‖ = R := by simpa only [mem_sphere, dist_zero_right] using hz
    intro hzero
    simp only [hzero, norm_zero] at hz'
    linarith
  constructor
  · intro a t ha hne ht
    obtain ⟨g, _, hoff, heq⟩ := hslices t ht
    exact (heq a ha).trans (hoff a hne)
  · intro t ht
    obtain ⟨g, hg, _, heq⟩ := hslices t ht
    apply (hg.mono (ball_subset_ball (by linarith : R ≤ 2 * R))).congr
    intro a ha
    exact heq a (by simpa only [mem_ball, dist_zero_right] using ha)

end KerRealBoundedHolomorphicCircleAgreement848
