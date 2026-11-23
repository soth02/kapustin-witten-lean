import Segment161

set_option autoImplicit false
noncomputable section
open KWP7Ball459
namespace OpenGradient161

/-- Contract C2 with the explicitly retained C1 interior clauses. No existence or cap trace is assumed. -/
theorem c2_contract (h : Space → ℝ) (c : Space) (a A : ℝ)
    (ha : 0 < a) (hA : 0 ≤ A) (hc : c 2 = 0)
    (hreg : ContDiffOn ℝ 2 h (Metric.ball c a))
    (hlap : ∀ x ∈ Metric.ball c a, lap h x = 0)
    (hodd : ∀ x ∈ Metric.ball c a, h (x - (2 * x 2) • axis 2) = -h x)
    (hbound : ∀ x ∈ Metric.ball c a, |h x| ≤ A)
    (hplane : ∀ x ∈ Metric.ball c a, x 2 = 0 → h x = 0)
    (hnonneg : ∀ x ∈ Metric.ball c a, 0 < x 2 → 0 ≤ h x)
    (X : Space) (hy : 0 ≤ X 2) (hX : ‖X - c‖ ≤ a / 2) :
    0 ≤ h X ∧ h X ≤ 6 * A * X 2 / a ∧
      6 * A * X 2 / a ≤ 6 * A * ‖X - c‖ / a := by
  exact closed_half_radius h c a A ha hA hc hreg hlap hbound hplane hnonneg X hy hX

theorem odd_implies_plane (h : Space → ℝ) (c : Space) (a : ℝ)
    (hodd : ∀ x ∈ Metric.ball c a, h (x - (2 * x 2) • axis 2) = -h x) :
    ∀ x ∈ Metric.ball c a, x 2 = 0 → h x = 0 := by
  intro x hx hx0
  have ho := hodd x hx
  simp only [hx0, mul_zero, zero_smul, sub_zero] at ho
  linarith

end OpenGradient161
