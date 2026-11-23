import S57R656Core
set_option autoImplicit false
open scoped Matrix BigOperators
namespace S57R656
noncomputable def rCj (k : Fin 8) (i j : Fin 48) : ℚ :=
  ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
    ((((raw b).getD k.val []).getD ((idx b).idxOf i.val) []).getD
      ((idx b).idxOf j.val) 0)
  else 0

theorem cast_rCj (k : Fin 8) (i j : Fin 48) :
    (rCj k i j : ℝ) = Cj k i j := by
  simp only [rCj, Cj, Rat.cast_sum, apply_ite, Rat.cast_zero]

theorem rCj_000 : rCj 0 0 0 = -25061/1000000 := by decide +kernel

theorem rCj_001 : rCj 0 0 1 = 0 := by decide +kernel

theorem rCj_nonzero : rCj 0 0 0 ≠ 0 := by
  rw [rCj_000]
  norm_num

theorem same_group_0_last : ∃ g : Fin 8, 0 ∈ idx g ∧ 42 ∈ idx g := by
  exact ⟨0, by decide⟩
theorem same_group_24_last : ∃ g : Fin 8, 24 ∈ idx g ∧ 40 ∈ idx g := by
  exact ⟨3, by decide⟩
theorem different_groups : ¬ ∃ g : Fin 8, 0 ∈ idx g ∧ 1 ∈ idx g := by decide

theorem rCj_square_000 :
    ∑ t : Fin 48, rCj 0 0 t * rCj 0 t 0 =
      37726764827/500000000000 := by decide +kernel

theorem cast_square (k l : Fin 8) (i j : Fin 48) :
    ((∑ t : Fin 48, rCj k i t * rCj l t j : ℚ) : ℝ) =
      (Cj k * Cj l) i j := by
  simp only [Rat.cast_sum, Rat.cast_mul, cast_rCj, Matrix.mul_apply]
end S57R656
