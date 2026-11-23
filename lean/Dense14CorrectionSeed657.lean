import Dense14Data657
set_option autoImplicit false
open scoped Matrix BigOperators
namespace Dense14Structural657

noncomputable def rc (l : Fin 8) (i j : Fin 48) : ℚ :=
  ∑ g : Fin 8, if i.val ∈ idx g ∧ j.val ∈ idx g then
    (((raw g).getD l.val []).getD ((idx g).idxOf i.val) []).getD ((idx g).idxOf j.val) 0 else 0

theorem cast_ite657 (p : Prop) [Decidable p] (a b : ℚ) :
    ((if p then a else b : ℚ) : ℝ) = if p then (a : ℝ) else (b : ℝ) := by
  split_ifs <;> rfl

theorem Cj_cast (l : Fin 8) (i j : Fin 48) : Cj l i j = (rc l i j : ℝ) := by
  simp only [Cj, rc, Rat.cast_sum, cast_ite657, Rat.cast_zero]

theorem correction_group14 (l : Fin 8) (j : Fin 48) : Cj l 14 j =
    if j.val ∈ idx 0 then
      (((((raw 0).getD l.val []).getD 2 []).getD ((idx 0).idxOf j.val) 0 : ℚ) : ℝ)
    else 0 := by
  simp only [Cj, Fin.sum_univ_eight, idx, Matrix.cons_val]
  norm_num [List.idxOf_cons, Fin.coe_ofNat_eq_mod]

theorem raw0_row14 : ((raw 0).getD 0 []).getD 2 [] =
    [(-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000),
      (22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000)] := by
  rfl

theorem correction_literal_14 : Cj 0 14 14 = (-9411 / 1000000 : ℝ) := by
  rw [correction_group14]
  change (if (14 : ℕ) ∈ idx 0 then
    (((((raw 0).getD 0 []).getD 2 []).getD ((idx 0).idxOf 14) 0 : ℚ) : ℝ)
    else 0) = _
  rw [raw0_row14]
  norm_num [idx, List.idxOf_cons]

theorem Cj_symm (l : Fin 8) (i j : Fin 48) : Cj l i j = Cj l j i :=
  CPhysUnit557ConcreteCorrection239Values.literal_concrete_correction_values.2.1 l i j

theorem A_symm (z : ℝ) (i j : Fin 48) : A48 z i j = A48 z j i := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [Cj_symm l i j]

end Dense14Structural657
