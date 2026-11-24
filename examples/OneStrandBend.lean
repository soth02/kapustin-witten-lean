import KWExistentialMinimum

/-! Apply the two-strand theorem along the amplitude slice (a, 0).
The second strand stays in the boundary geometry with zero bend amplitude. -/
namespace KWScaffold
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget

theorem one_strand_bend :
    ∃ d : Data, ValidData d ∧ ScalarData d ∧
      ∃ ε C ρ r : ℝ, 0 < ρ ∧ 0 < r ∧
        ∀ a : ℝ, |a| < ρ →
          ∃ v : Correction, Good d ε C ![a, 0] v ∧
            ∀ w : Correction, Competitor d r ![a, 0] w → AgreeOnHalfSpace v w := by
  obtain ⟨d, hd, hs, minimum⟩ := KWExistentialSource.exists_valid_scalar_minimum_kw_target
  obtain ⟨ε, _, _, C, hC, ρ, hρ, r, hr, budget, solve⟩ := minimum hd hs
  refine ⟨d, hd, hs, ε, C, ρ, r, hρ, hr, ?_⟩
  intro a small
  have smallPair : amplitudeSize ![a, 0] < ρ := by simpa [amplitudeSize] using small
  obtain ⟨_, ⟨v, good⟩, unique⟩ := solve ![a, 0] smallPair
  have inBall := good_is_competitor d ε C ρ r ![a, 0] v hC smallPair budget good
  exact ⟨v, good, fun w hw => unique v w inBall hw⟩

end KWScaffold

#print axioms KWScaffold.one_strand_bend
