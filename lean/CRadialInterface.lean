import CHalfLineHardy

/-! # Shared interface for the radial energy identities (dispatch 006)

`E` is a real Hilbert space (the angular fibre), `G` a real normed space (the
graph domain of the angular operator).  `J` is the domain inclusion and `B` the
angular operator, **both bounded on `G` only** — `B` is *not* assumed bounded as
a map `E → E`, so a genuinely unbounded angular operator is still permitted.
`G` is never identified with `E`, and `B` is never assumed to be a matrix.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace KWCRadialInterface

open MeasureTheory Set intervalIntegral
open scoped ContDiff Topology InnerProductSpace RealInnerProductSpace

variable {E G : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The explicit symmetry hypothesis relating the inclusion and the operator. -/
def SymmetricPair (J B : G →L[ℝ] E) : Prop := ∀ x y : G, ⟪J x, B y⟫_ℝ = ⟪B x, J y⟫_ℝ

variable (J B : G →L[ℝ] E)

/-- The radial field. -/
abbrev Vfun (U : ℝ → G) : ℝ → E := fun r => J (U r)
/-- The angular image along the radius. -/
abbrev Wfun (U : ℝ → G) : ℝ → E := fun r => B (U r)

omit [CompleteSpace E] in
/-- Differentiation passes through a continuous linear map: no integration-by-parts
identity is assumed here, only smoothness and linearity. -/
theorem hasDerivAt_comp_clm (T : G →L[ℝ] E) {U : ℝ → G}
    (hU : ∀ r, HasDerivAt U (deriv U r) r) (r : ℝ) :
    HasDerivAt (fun s => T (U s)) (T (deriv U r)) r :=
  (T.hasFDerivAt.comp_hasDerivAt r (hU r))

/-- **The key derivative identity.**  `d⟪V,W⟫/dr = 2⟪V′,W⟫`, using the symmetry
hypothesis and the actual derivative of `B ∘ U`. -/
theorem hasDerivAt_inner (hsym : SymmetricPair J B) {U : ℝ → G}
    (hU : ∀ r, HasDerivAt U (deriv U r) r) (r : ℝ) :
    HasDerivAt (fun s => ⟪Vfun J U s, Wfun B U s⟫_ℝ)
      (2 * ⟪J (deriv U r), B (U r)⟫_ℝ) r := by
  have h1 : HasDerivAt (fun s => J (U s)) (J (deriv U r)) r := hasDerivAt_comp_clm J hU r
  have h2 : HasDerivAt (fun s => B (U s)) (B (deriv U r)) r := hasDerivAt_comp_clm B hU r
  have h := h1.inner ℝ h2
  -- ⟪J U, B U'⟫ = ⟪B U, J U'⟫ = ⟪J U', B U⟫
  have hswap : ⟪J (U r), B (deriv U r)⟫_ℝ = ⟪J (deriv U r), B (U r)⟫_ℝ := by
    rw [hsym (U r) (deriv U r), real_inner_comm]
  convert h using 1
  rw [hswap]; ring

/-- Smoothness of `U` gives the pointwise derivative hypothesis used throughout. -/
theorem hasDerivAt_of_contDiff {U : ℝ → G} (hU : ContDiff ℝ (∞ : WithTop ℕ∞) U) (r : ℝ) :
    HasDerivAt U (deriv U r) r :=
  (hU.differentiable (by simp) r).hasDerivAt

end KWCRadialInterface
