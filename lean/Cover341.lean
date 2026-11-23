import Triangle341

set_option autoImplicit false
noncomputable section
namespace HRKTriangle341
open MeasureTheory Set HRKFiniteRank314

/-- One finite ambient centre set is selected before the family member. -/
theorem rkC_finite_cover (R : ℝ) (hR : 0 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : Set (Lp F 2 (mu R)), t.Finite ∧
      KWEnergyRestrict170.rkFamily R ⊆ ⋃ y ∈ t, Metric.ball y ε := by
  obtain ⟨N, hN, hmesh⟩ := HRKCover340.mesh_choice R hR ε hε
  obtain ⟨happrox, t, ht, hnet⟩ := HRKCover340.supplier_seam R hR N hN ε hε
  refine ⟨t, ht, ?_⟩
  change ∀ f : Lp F 2 (mu R), f ∈ KWEnergyRestrict170.rkFamily R →
    f ∈ ⋃ y ∈ t, Metric.ball y ε
  intro f hf
  obtain ⟨g, hg, hgnorm, herr⟩ := happrox f hf
  obtain ⟨y, hy, hgy⟩ := hnet g hg hgnorm
  have hfy : ‖f - y‖ < ε := by
    calc
      ‖f - y‖ ≤ ‖f - g‖ + ‖g - y‖ := three_point R f g y
      _ < ε / 2 + ε / 2 := add_lt_add (herr.trans_lt hmesh) hgy
      _ = ε := by ring
  exact Set.mem_iUnion.2 ⟨y, Set.mem_iUnion.2 ⟨hy,
    Metric.mem_ball.2 (by simpa only [dist_eq_norm] using hfy)⟩⟩

theorem rkC_literal (R : ℝ) (hR : 0 ≤ R) : KWEnergyRestrict170.HRK R := by
  apply Metric.totallyBounded_iff.2
  intro ε hε
  exact rkC_finite_cover R hR ε hε

theorem hrk_universal : ∀ R : ℝ, 0 ≤ R → KWEnergyRestrict170.HRK R :=
  rkC_literal

/-- The radius expression and its caller guard are preserved literally. -/
theorem hrk_at_existing_seam (R0 a : ℝ) (hseam : 0 ≤ max R0 (2 * a)) :
    KWEnergyRestrict170.HRK (max R0 (2 * a)) :=
  hrk_universal (max R0 (2 * a)) hseam

end HRKTriangle341
