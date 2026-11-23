import CPhysData

set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace KWCPhys363

theorem Dn_zero (n : ℤ) : Dn n (0 : P) := by
  constructor
  · refine ⟨fun _ => 0, contDiffOn_const, ?_⟩
    intro h φ
    ext k
    simp [reconstruction, mv]
  · exact ⟨1, zero_lt_one, fun _ _ => rfl⟩

theorem D0r_zero : D0r (0 : P0) := by
  constructor
  · refine ⟨fun _ => 0, contDiffOn_const, ?_⟩
    intro h φ
    ext k
    simp [realReconstruction, mvReal]
  · exact ⟨1, zero_lt_one, fun _ _ => rfl⟩

noncomputable def constantProfile : P := fun _ _ => 1
noncomputable def constantRealProfile : P0 := fun _ _ => 1

theorem collar_test_height (ε : ℝ) (hε : 0 < ε) :
    ∃ h : Height, (h : ℝ) < ε := by
  have hp : 0 < min (ε / 2) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
  have hl : min (ε / 2) (1 / 2 : ℝ) ≤ 1 :=
    le_trans (min_le_right _ _) (by norm_num)
  refine ⟨⟨min (ε / 2) (1 / 2 : ℝ), hp, hl⟩, ?_⟩
  have he := min_le_left (ε / 2) (1 / 2 : ℝ)
  change min (ε / 2) (1 / 2 : ℝ) < ε
  linarith

theorem constant_not_Dn (n : ℤ) : ¬ Dn n constantProfile := by
  intro hg
  obtain ⟨ε, hε, he⟩ := hg.2
  obtain ⟨h, hh⟩ := collar_test_height ε hε
  have hf := congrFun (he h hh) (0 : Fin 24)
  norm_num [constantProfile] at hf

theorem constant_not_D0r : ¬ D0r constantRealProfile := by
  intro hg
  obtain ⟨ε, hε, he⟩ := hg.2
  obtain ⟨h, hh⟩ := collar_test_height ε hε
  have hf := congrFun (he h hh) (0 : Fin 24)
  norm_num [constantRealProfile] at hf

theorem pole_point (φ : ℝ) : spherePoint ⟨1, endpoint_in_height⟩ φ = ![0,0,1] := by
  simp [spherePoint]

/-- The actual endpoint value is read by the domain, at every azimuth. -/
theorem pole_independence (n : ℤ) (g : P) (hg : Dn n g) (φ ψ : ℝ) :
    reconstruction n g ⟨1, endpoint_in_height⟩ φ =
      reconstruction n g ⟨1, endpoint_in_height⟩ ψ := by
  obtain ⟨F, _, hF⟩ := hg.1
  rw [← hF, ← hF, pole_point, pole_point]

theorem square_zero : square (0 : C24) = 0 := by simp [square]
theorem AnDensity_zero (n : ℤ) (h : ℝ) : AnDensity n (0 : P) h = 0 := by
  simp [AnDensity, extend, heightDeriv, angular, mv, square]
theorem An_zero (n : ℤ) : An n (0 : P) = 0 := by
  simp [An, AnDensity_zero]

end KWCPhys363
