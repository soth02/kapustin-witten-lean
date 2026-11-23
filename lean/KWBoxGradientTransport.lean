import KWBoxCoordinateTransport
import Main685J

set_option autoImplicit false
open KWCoordinateLaplacian KWRLap453 KWP7Ball459
namespace KWBoxGradientTransport

/-- The original Cartesian product ball supplies both bounds, including the positive
trace of the physical Hessian. The constant is uniform in the center and in the field. -/
theorem inner_estimate (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Point → ℝ) (P : Point) (a b : ℝ),
      ContDiff ℝ 2 u → 0 ≤ a → 0 ≤ b →
      (∀ p ∈ Metric.closedBall P r, |u p| ≤ a) →
      (∀ p ∈ Metric.closedBall P r, |classicalLap u p| ≤ b) →
      ‖fderiv ℝ u P‖ ≤ C*(a+b) := by
  let D := ‖(chart.symm : Point →L[ℝ] Space)‖
  refine ⟨(3/r+5/2*r)*D,by dsimp [D]; positivity,?_⟩
  intro u P a b hu ha hb hv hLap
  have data : BallData (u ∘ chart) (chart.symm P) r a b := by
    refine ⟨Set.univ,isOpen_univ,Set.subset_univ _,(hu.comp chart.contDiff).contDiffOn,ha,hb,?_,?_⟩
    · exact fun x hx => hv _ (chart_mem_closedBall P hx)
    · intro x hx
      rw [lap_chart]
      exact hLap _ (chart_mem_closedBall P hx)
  have h := scaled_of_unit KWP7Ball685.p7Ball_r1 _ _ _ _ _ hr data
  have he : ‖fderiv ℝ (u ∘ chart) (chart.symm P)‖ ≤ (3/r)*a+(5/2*r)*b := by
    apply (le_of_mul_le_mul_left _ hr)
    calc
      _ ≤ 3*a+(5/2)*r^2*b := h
      _ = r*((3/r)*a+(5/2*r)*b) := by field_simp; ring
  calc
    _ ≤ ‖fderiv ℝ (u ∘ chart) (chart.symm P)‖*D := physical_derivative_bound u P
    _ ≤ ((3/r)*a+(5/2*r)*b)*D := mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ ≤ _ := by
      have h1 := mul_nonneg (show 0 ≤ 3/r by positivity) hb
      have h2 := mul_nonneg (show 0 ≤ 5/2*r by positivity) ha
      have sums : (3/r)*a+(5/2*r)*b ≤ (3/r+5/2*r)*(a+b) := by nlinarith only [h1,h2]
      calc
        _ ≤ ((3/r+5/2*r)*(a+b))*D := mul_le_mul_of_nonneg_right sums (norm_nonneg _)
        _ = _ := by ring

end KWBoxGradientTransport
