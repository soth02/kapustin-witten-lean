import Join467
set_option autoImplicit false
noncomputable section
namespace KWE2499
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467
open scoped ContDiff

noncomputable def sqDist (p q : Point) : ℝ :=
  (p.1-q.1)^2 + (p.2.1-q.2.1)^2 + (p.2.2-q.2.2)^2
noncomputable def eClosedBall (a : Point) (r : ℝ) : Set Point :=
  {p | sqDist p a ≤ r^2}
noncomputable def CH (k : ℕ) (f : Point → ℝ) (s : Set Point) : Prop :=
  ContDiffOn ℝ k f s ∧ ∀ j : ℕ, j ≤ k → ∃ C : ℝ, 0 ≤ C ∧
    ∀ p ∈ s, ∀ q ∈ s,
      ‖iteratedFDeriv ℝ j f p - iteratedFDeriv ℝ j f q‖ ≤
        C * (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ)
noncomputable def LocalCH (k : ℕ) (f : Point → ℝ) : Prop :=
  ∀ a : Point, ∀ r : ℝ, 0 < r → eClosedBall a r ⊆ scalarHalfSpace →
    CH k f (eClosedBall a r)

-- Qualitative local versions used in W491 S3 and S4, with alpha = 1/4.
-- These quantify over arbitrary scalar right-hand sides, not just the nonlinear one.
noncomputable def E2c491 : Prop :=
  ∀ u f : Point → ℝ, ContDiffOn ℝ 2 u scalarHalfSpace →
    (∀ p ∈ scalarHalfSpace, classicalLap u p = f p) →
    LocalCH 0 f → LocalCH 2 u
noncomputable def E2d491 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ u f : Point → ℝ, ContDiffOn ℝ 2 u scalarHalfSpace →
    (∀ p ∈ scalarHalfSpace, classicalLap u p = f p) →
    LocalCH k f → LocalCH (k+2) u
noncomputable def rhs (u : Point → ℝ) (p : Point) : ℝ :=
  -coefficient p * Real.exp (-2 * u p)

-- One fallback calculus premise: W491 S2 and the nonlinear paragraph of S4.
-- No PDE, Laplacian, E2Lean, or smoothness conclusion occurs in this premise.
noncomputable def HolderCalculus491 : Prop :=
  (∀ f : Point → ℝ, ContDiffOn ℝ 2 f scalarHalfSpace → LocalCH 0 f) ∧
  (∀ k : ℕ, ∀ u : Point → ℝ,
    ContDiffOn ℝ (∞ : WithTop ℕ∞) coefficient scalarHalfSpace →
    LocalCH k u → LocalCH k (rhs u))
end KWE2499
