import Leaves659
import HalfSpace651
/-! Review 659 seam probe (review-local): L4's conclusion feeds A1 = KWComparison651.bounded_halfSpace_nonpositive
clause for clause, for any f and R0; and L4 ∧ A1 give f ≤ 0 on the exterior. Kernel check of the Contract's A1 seam. -/
set_option autoImplicit false
noncomputable section
namespace KWHBar662
open KWCoordinateLaplacian KWScalarEnd124

theorem exterior_nonpositive (h4 : KWHBarRoute659.L4) (f : Point → ℝ) (R0 : ℝ) (hR : 0 < R0)
    (hc : ContinuousOn f {p : Point | 0 < p.2.2 ∧ R0 ≤ rad p.1 p.2.1 p.2.2})
    (hb : ∃ B : ℝ, ∀ p : Point, 0 < p.2.2 → R0 ≤ rad p.1 p.2.1 p.2.2 → f p ≤ B)
    (hn : ∀ q : Point, (q.2.2 = 0 ∨ rad q.1 q.2.1 q.2.2 = R0) →
      ∀ᶠ p in nhds q, 0 < p.2.2 → R0 ≤ rad p.1 p.2.1 p.2.2 → f p < 0)
    (hs : ∀ p : Point, 0 < p.2.2 → R0 < rad p.1 p.2.1 p.2.2 → 0 < f p →
      SliceRegular f p ∧ 0 ≤ laplacian f p) :
    ∀ p : Point, 0 < p.2.2 → R0 ≤ rad p.1 p.2.1 p.2.2 → f p ≤ 0 := by
  obtain ⟨h1, h2, h3, h5, h6, h7⟩ := h4 f R0 hR hc hb hn hs
  intro p hy hr
  exact (h7 p hy hr).trans (KWComparison651.bounded_halfSpace_nonpositive _ h1 h2 h3 h5 h6 p hy.le)

end KWHBar662
