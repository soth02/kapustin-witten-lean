import Minimum523
set_option autoImplicit false
namespace KWGT231MinA

noncomputable def perturb (R e : ℝ) (v : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) : ℝ := v x + e * (R^2 - (x 0^2 + x 1^2 + x 2^2))

/-- The single remaining analytic package: the explicit quadratic perturbation
has strict negative Laplacian and preserves boundary nonnegativity, and its
nonnegative values for every positive epsilon imply nonnegativity of v. -/
noncomputable def EpsilonPerturbationLimit : Prop :=
  ∀ (R : ℝ) (v : (Fin 3 → ℝ) → ℝ), 0 < R →
    ContinuousOn v (closure (HalfBall R)) →
    ContDiffOn ℝ 2 v (HalfBall R) →
    (∀ x ∈ HalfBall R, claplace v x ≤ 0) →
    (∀ x ∈ frontier (HalfBall R), 0 ≤ v x) →
    (∀ e : ℝ, 0 < e →
      ContinuousOn (perturb R e v) (closure (HalfBall R)) ∧
      ContDiffOn ℝ 2 (perturb R e v) (HalfBall R) ∧
      (∀ x ∈ HalfBall R, claplace (perturb R e v) x < 0) ∧
      (∀ x ∈ frontier (HalfBall R), 0 ≤ perturb R e v x)) ∧
    ((∀ e : ℝ, 0 < e → ∀ x ∈ HalfBall R, 0 ≤ perturb R e v x) →
      ∀ x ∈ HalfBall R, 0 ≤ v x)

theorem halfBallMinPrinciple_of_epsilon (he : EpsilonPerturbationLimit) :
    HalfBallMinPrinciple := by
  intro R v hR hc hd hl hb
  obtain ⟨hpert, hlim⟩ := he R v hR hc hd hl hb
  apply hlim
  intro e hepos
  obtain ⟨hpc, hpd, hpl, hpb⟩ := hpert e hepos
  exact strictHalfBallMinPrinciple R (perturb R e v) hR hpc hpd hpl hpb
end KWGT231MinA
