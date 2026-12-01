import KWReferenceCurvatureGoal

noncomputable section
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget
open scoped ContDiff

namespace KWFixedProfiles

/-- Use the constructed reference scalar, centers and cutoffs with two prescribed profiles. -/
def datum (b : Fin 2 → ℝ → ℝ) : Data :=
  { KWReferenceCurvature.datum with profile := b }

theorem curve (b : Fin 2 → ℝ → ℝ) (s : Amplitude) (j : Fin 2) (t : ℝ) :
    gamma (datum b) s j t 2 = s j * b j t := rfl

/-- Constants may depend on the fixed pair of profiles. Both amplitudes are chosen last. -/
theorem minimum (b : Fin 2 → ℝ → ℝ)
    (hb : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (b j) ∧ HasCompactSupport (b j)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/4 ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ r : ℝ, 0 < r ∧ C*ρ ≤ r ∧
    ∀ s : Amplitude, amplitudeSize s < ρ →
      ValidGeometry (datum b) s ∧
      (∃ v : Correction, Good (datum b) ε C s v) ∧ Unique (datum b) r s := by
  obtain ⟨ha, hr₁, hr₂, hsep, hY, _, hrest⟩ :=
    KWDataExist212.withScalar_valid KWReferenceCurvature.scalar
  have hd : ValidData (datum b) := ⟨ha, hr₁, hr₂, hsep, hY, hb, hrest⟩
  exact KWAdjointCurvature.minimum_target (datum b) hd KWReferenceCurvature.scalar_data

end KWFixedProfiles
