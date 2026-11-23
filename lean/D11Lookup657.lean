import D11Port657Data
set_option autoImplicit false
namespace CPhysUnit557DenseRows11Polynomial657

theorem idx0_657 : idx 0 = [0, 9, 14, 16, 27, 37, 41, 42] := rfl
theorem idx1_657 : idx 1 = [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := rfl
theorem idx2_657 : idx 2 = [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := rfl
theorem idx3_657 : idx 3 = [3, 13, 17, 18, 24, 33, 38, 40] := rfl
theorem idx4_657 : idx 4 = [6, 45] := rfl
theorem idx5_657 : idx 5 = [7, 23, 32, 46] := rfl
theorem idx6_657 : idx 6 = [8, 22, 31, 47] := rfl
theorem idx7_657 : idx 7 = [21, 30] := rfl

theorem lookup_rat657 :
    ((((raw 2).getD 0 []).getD 2 []).getD 2 0 : ℚ) = 4859 / 250000 := rfl

theorem lookup_real657 :
    (((((raw 2).getD 0 []).getD 2 []).getD 2 0 : ℚ) : ℝ) = 4859 / 250000 := by
  rw [lookup_rat657]
  norm_num

theorem lookup_nonzero657 :
    (((((raw 2).getD 0 []).getD 2 []).getD 2 0 : ℚ) : ℝ) ≠ 0 := by
  rw [lookup_real657]
  norm_num

theorem embedded_diagonal657 : Cj 0 11 11 = 4859 / 250000 := by
  norm_num [Cj, idx0_657, idx1_657, idx2_657, idx3_657,
    idx4_657, idx5_657, idx6_657, idx7_657, Fin.sum_univ_eight,
    Fin.coe_ofNat_eq_mod]
  exact lookup_real657

theorem diagonal_member657 : ∃ g : Fin 8,
    (11 : Fin 48).val ∈ idx g ∧ (11 : Fin 48).val ∈ idx g := by
  exact ⟨2, by decide, by decide⟩

theorem final_member657 : ∃ g : Fin 8,
    (35 : Fin 48).val ∈ idx g ∧ (43 : Fin 48).val ∈ idx g := by
  exact ⟨1, by decide, by decide⟩

theorem nonmember657 : ¬ ∃ g : Fin 8,
    (11 : Fin 48).val ∈ idx g ∧ (1 : Fin 48).val ∈ idx g := by decide

end CPhysUnit557DenseRows11Polynomial657
