import Dense12Data
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense12
theorem Cj_row_1 (l : Fin 8) (j : Fin 48) : Cj l 1 j =
    if j.val ∈ idx 1 then (((((raw 1).getD l.val []).getD 0 []).getD ((idx 1).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_2 (l : Fin 8) (j : Fin 48) : Cj l 2 j =
    if j.val ∈ idx 2 then (((((raw 2).getD l.val []).getD 0 []).getD ((idx 2).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_4 (l : Fin 8) (j : Fin 48) : Cj l 4 j =
    if j.val ∈ idx 2 then (((((raw 2).getD l.val []).getD 1 []).getD ((idx 2).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_5 (l : Fin 8) (j : Fin 48) : Cj l 5 j =
    if j.val ∈ idx 1 then (((((raw 1).getD l.val []).getD 1 []).getD ((idx 1).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_10 (l : Fin 8) (j : Fin 48) : Cj l 10 j =
    if j.val ∈ idx 1 then (((((raw 1).getD l.val []).getD 2 []).getD ((idx 1).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_11 (l : Fin 8) (j : Fin 48) : Cj l 11 j =
    if j.val ∈ idx 2 then (((((raw 2).getD l.val []).getD 2 []).getD ((idx 2).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_12 (l : Fin 8) (j : Fin 48) : Cj l 12 j =
    if j.val ∈ idx 2 then (((((raw 2).getD l.val []).getD 3 []).getD ((idx 2).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_15 (l : Fin 8) (j : Fin 48) : Cj l 15 j =
    if j.val ∈ idx 1 then (((((raw 1).getD l.val []).getD 3 []).getD ((idx 1).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_19 (l : Fin 8) (j : Fin 48) : Cj l 19 j =
    if j.val ∈ idx 2 then (((((raw 2).getD l.val []).getD 4 []).getD ((idx 2).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_20 (l : Fin 8) (j : Fin 48) : Cj l 20 j =
    if j.val ∈ idx 1 then (((((raw 1).getD l.val []).getD 4 []).getD ((idx 1).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_25 (l : Fin 8) (j : Fin 48) : Cj l 25 j =
    if j.val ∈ idx 2 then (((((raw 2).getD l.val []).getD 5 []).getD ((idx 2).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_26 (l : Fin 8) (j : Fin 48) : Cj l 26 j =
    if j.val ∈ idx 1 then (((((raw 1).getD l.val []).getD 5 []).getD ((idx 1).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_28 (l : Fin 8) (j : Fin 48) : Cj l 28 j =
    if j.val ∈ idx 1 then (((((raw 1).getD l.val []).getD 6 []).getD ((idx 1).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_29 (l : Fin 8) (j : Fin 48) : Cj l 29 j =
    if j.val ∈ idx 2 then (((((raw 2).getD l.val []).getD 6 []).getD ((idx 2).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_34 (l : Fin 8) (j : Fin 48) : Cj l 34 j =
    if j.val ∈ idx 2 then (((((raw 2).getD l.val []).getD 7 []).getD ((idx 2).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_35 (l : Fin 8) (j : Fin 48) : Cj l 35 j =
    if j.val ∈ idx 1 then (((((raw 1).getD l.val []).getD 7 []).getD ((idx 1).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_36 (l : Fin 8) (j : Fin 48) : Cj l 36 j =
    if j.val ∈ idx 1 then (((((raw 1).getD l.val []).getD 8 []).getD ((idx 1).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_39 (l : Fin 8) (j : Fin 48) : Cj l 39 j =
    if j.val ∈ idx 2 then (((((raw 2).getD l.val []).getD 8 []).getD ((idx 2).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_43 (l : Fin 8) (j : Fin 48) : Cj l 43 j =
    if j.val ∈ idx 1 then (((((raw 1).getD l.val []).getD 9 []).getD ((idx 1).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

theorem Cj_row_44 (l : Fin 8) (j : Fin 48) : Cj l 44 j =
    if j.val ∈ idx 2 then (((((raw 2).getD l.val []).getD 9 []).getD ((idx 2).idxOf j.val) 0 : ℚ) : ℝ) else 0 := by
  unfold Cj
  rw [Fin.sum_univ_eight]
  dsimp only [idx, Matrix.cons_val]
  norm_num [Fin.coe_ofNat_eq_mod, List.idxOf_cons]

end Dense12