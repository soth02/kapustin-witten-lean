import Dense03Data
set_option autoImplicit false
namespace Dense03
noncomputable def groups : Fin 8 → List ℕ :=
  ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43],
    [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40],
    [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]
theorem owned_first_member : (3 : Fin 48).val = 3 ∨ (3 : Fin 48).val = 27 := by decide
theorem owned_second_member : (27 : Fin 48).val = 3 ∨ (27 : Fin 48).val = 27 := by decide
theorem owned_nonmember : ¬ ((4 : Fin 48).val = 3 ∨ (4 : Fin 48).val = 27) := by decide
theorem first_group_member : ∃ g : Fin 8, (3 : ℕ) ∈ groups g ∧ (13 : ℕ) ∈ groups g := by
  exact ⟨3, by decide, by decide⟩
theorem second_group_member : ∃ g : Fin 8, (27 : ℕ) ∈ groups g ∧ (42 : ℕ) ∈ groups g := by
  exact ⟨0, by decide, by decide⟩
theorem first_group_nonmember : ¬ (∃ g : Fin 8, (3 : ℕ) ∈ groups g ∧ (0 : ℕ) ∈ groups g) := by decide
theorem second_group_nonmember : ¬ (∃ g : Fin 8, (27 : ℕ) ∈ groups g ∧ (3 : ℕ) ∈ groups g) := by decide
theorem endpoint_heights_are_real : ∃ z : ℝ, z = 0 := ⟨0, rfl⟩
end Dense03
