import CRadialInterface

/-! # The vector quadratic inequality for the radial form

`‖w‖² ≤ 2(‖w‖² + ⟪v,w⟫) + ‖v‖²`, directly from `‖v+w‖² ≥ 0`.

This is the genuine inner-product-space statement.  The **scalar** arithmetic
`b*b ≤ 2*(b*b+b)+1` is already certified as
`KWIndicialGapTranslation.quadratic_control` and is deliberately **not** reproved
here; likewise `quadratic_nonnegative`.
-/

noncomputable section

namespace KWCRadialQuadratic

open scoped InnerProductSpace RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vector version of the quadratic control, from `0 ≤ ‖v + w‖²`. -/
theorem norm_sq_le_two_form_add (v w : E) :
    ‖w‖ ^ 2 ≤ 2 * (‖w‖ ^ 2 + ⟪v, w⟫_ℝ) + ‖v‖ ^ 2 := by
  have h : (0:ℝ) ≤ ‖v + w‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real] at h
  linarith

/-- Nonnegativity of the radial quadratic form under the explicit angular
hypothesis.  This is *assumed* of the angular operator, never derived from
symmetry or from a large operator norm. -/
def AngularFormNonneg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J B : G →L[ℝ] E) : Prop := ∀ u : G, 0 ≤ ‖B u‖ ^ 2 + ⟪J u, B u⟫_ℝ

end KWCRadialQuadratic
