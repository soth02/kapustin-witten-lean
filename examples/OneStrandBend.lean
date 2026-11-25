import KWTwoStrandReference

/-! Apply the two-strand theorem along the amplitude slice (a, 0).
The import exposes the named reference geometry and the realized displacement.
The existential below preserves the original example interface. For the constant
bounds and the constructed solution's membership in the competitor ball, use
KWTwoStrandReference.one_strand_reference. -/
namespace KWScaffold
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget

theorem one_strand_bend :
    ∃ d : Data, ValidData d ∧ ScalarData d ∧
      ∃ ε C ρ r : ℝ, 0 < ρ ∧ 0 < r ∧
        ∀ a : ℝ, |a| < ρ →
          ∃ v : Correction, Good d ε C ![a, 0] v ∧
            ∀ w : Correction, Competitor d r ![a, 0] w → AgreeOnHalfSpace v w := by
  obtain ⟨_, _, _, hd, hs, _⟩ := KWTwoStrandReference.reference_minimum
  obtain ⟨ε, C, ρ, r, _, _, _, hρ, hr, _, solve⟩ := KWTwoStrandReference.one_strand_reference
  refine ⟨KWReferenceCurvature.datum, hd, hs, ε, C, ρ, r, hρ, hr, ?_⟩
  intro a small
  obtain ⟨_, _, _, v, good, _, unique⟩ := solve a small
  exact ⟨v, good, unique⟩

-- A positive allowed amplitude changes the first physical curve.
example : ∃ (s : Amplitude) (ε C : ℝ) (v : Correction),
    gamma KWReferenceCurvature.datum s 0 0 2 ≠ gamma KWReferenceCurvature.datum 0 0 0 2 ∧
    Good KWReferenceCurvature.datum ε C s v :=
  KWTwoStrandReference.genuinely_bent

end KWScaffold

#print axioms KWScaffold.one_strand_bend
