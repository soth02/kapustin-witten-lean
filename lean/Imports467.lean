import EClassical453
import Barrier437
set_option autoImplicit false
noncomputable section
namespace KWEJoin467
open KWCoordinateLaplacian KWDataExist212 KWMinimumTarget KWTargetApproximation KWBarrier437 KWRLap453
open scoped ContDiff

noncomputable def coefficient (p : Point) : ℝ :=
  KWPolynomialKWReconstruction.potential (roots (withScalar scal)) p
noncomputable def residual (u : Point → ℝ) (p : Point) : ℝ :=
  classicalLap u p + coefficient p * Real.exp (-2 * u p)
noncomputable def BarrierHyp (lo hi : Point → ℝ) : Prop :=
  ContDiffOn ℝ 2 lo scalarHalfSpace ∧ ContDiffOn ℝ 2 hi scalarHalfSpace ∧
  (∀ p ∈ scalarHalfSpace, lo p ≤ hi p) ∧
  (∀ p ∈ scalarHalfSpace, 0 ≤ residual lo p) ∧
  (∀ p ∈ scalarHalfSpace, residual hi p ≤ 0)

-- 452 PROOF.md §2: "Conclusion: a solution v ∈ C^{2,α}(Ω̄') of"
-- "-Δv = f(x,v), v = g on ∂Ω', with φ ≤ v ≤ ψ."
-- IMPORTANT: the card's open-half-space E1Lean packages that bounded-domain
-- result WITH the exhaustion/interior-compactness argument of 452 §3.
-- This is not a literal Lean transcription of the bounded-domain E1 alone.
noncomputable def E1Lean : Prop :=
  ∀ lo hi : Point → ℝ, ContDiffOn ℝ (∞ : WithTop ℕ∞) coefficient scalarHalfSpace →
  BarrierHyp lo hi → ∃ u : Point → ℝ,
    ContDiffOn ℝ 2 u scalarHalfSpace ∧
    (∀ p ∈ scalarHalfSpace, residual u p = 0) ∧
    (∀ p ∈ scalarHalfSpace, lo p ≤ u p ∧ u p ≤ hi p)

-- 452 PROOF.md §2: "E2d: Thm 6.17 (interior higher regularity:"
-- "f ∈ C^{k,α} ⇒ v ∈ C^{k+2,α}) for the bootstrap."
-- Specialized bootstrap package, a named assumption, never proved here.
noncomputable def E2Lean : Prop :=
  ∀ u : Point → ℝ, ContDiffOn ℝ (∞ : WithTop ℕ∞) coefficient scalarHalfSpace →
    ContDiffOn ℝ 2 u scalarHalfSpace →
    (∀ p ∈ scalarHalfSpace, residual u p = 0) →
    ContDiffOn ℝ (∞ : WithTop ℕ∞) u scalarHalfSpace
end KWEJoin467
