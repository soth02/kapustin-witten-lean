import KWReferenceCurvatureGoal

/-! Public consequences on the concrete reference geometry. -/
namespace KWTwoStrandReference
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget
open KWReferenceCurvature (datum)

/-- Both centers, profile normalization, scalar hypotheses and the minimum hold on one datum. -/
theorem reference_minimum :
    center datum 0 = 4 ∧ center datum 1 = -4 ∧
    (∀ j : Fin 2, datum.profile j 0 = 1) ∧
    ValidData datum ∧ ScalarData datum ∧ MinimumKWTarget datum := by
  obtain ⟨hd, hs, hm, _⟩ := KWReferenceCurvature.reference_with_error
  exact ⟨KWDataExist212.dstar_center0, KWDataExist212.dstar_center1,
    KWTargetAdmissibleDataFixture.profiles_nonzero, hd, hs, hm⟩

/-- Vary only the first amplitude. At parameter zero its displacement is exactly a;
the second curve agrees with its unbent curve at every parameter. -/
theorem one_strand_reference :
    ∃ ε C ρ r : ℝ, 0 < ε ∧ ε < 1/4 ∧ 0 ≤ C ∧ 0 < ρ ∧ 0 < r ∧ C * ρ ≤ r ∧
      ∀ a : ℝ, |a| < ρ →
        gamma datum ![a, 0] 0 0 2 = a ∧
        (∀ t : ℝ, gamma datum ![a, 0] 1 t = gamma datum 0 1 t) ∧
        ValidGeometry datum ![a, 0] ∧
        ∃ v : Correction, Good datum ε C ![a, 0] v ∧ Competitor datum r ![a, 0] v ∧
          ∀ w : Correction, Competitor datum r ![a, 0] w → AgreeOnHalfSpace v w := by
  obtain ⟨_, _, profiles, hd, hs, hm⟩ := reference_minimum
  obtain ⟨ε, hε, hq, C, hC, ρ, hρ, r, hr, budget, solve⟩ := hm hd hs
  refine ⟨ε, C, ρ, r, hε, hq, hC, hρ, hr, budget, ?_⟩
  intro a small
  have smallPair : amplitudeSize ![a, 0] < ρ := by simpa [amplitudeSize] using small
  obtain ⟨geometry, ⟨v, good⟩, unique⟩ := solve ![a, 0] smallPair
  have inBall := good_is_competitor datum ε C ρ r ![a, 0] v hC smallPair budget good
  refine ⟨?_, ?_, geometry, v, good, inBall, fun w hw => unique v w inBall hw⟩
  · change a * datum.profile 0 0 = a
    rw [profiles, mul_one]
  · intro t
    rfl

/-- Some amplitude moves the first strand at parameter zero and admits a good correction.
The proof takes half the threshold supplied by one_strand_reference. -/
theorem genuinely_bent :
    ∃ (s : Amplitude) (ε C : ℝ) (v : Correction),
      gamma datum s 0 0 2 ≠ gamma datum 0 0 0 2 ∧ Good datum ε C s v := by
  obtain ⟨ε, C, ρ, _, _, _, _, hρ, _, _, solve⟩ := one_strand_reference
  have pos : 0 < ρ / 2 := half_pos hρ
  obtain ⟨moved, _, _, v, good, _, _⟩ := solve (ρ / 2) (by simpa [abs_of_pos pos] using half_lt_self hρ)
  refine ⟨![ρ / 2, 0], ε, C, v, ?_, good⟩
  rw [moved]
  change ρ / 2 ≠ (0 : ℝ) * datum.profile 0 0
  simpa using ne_of_gt pos

end KWTwoStrandReference
