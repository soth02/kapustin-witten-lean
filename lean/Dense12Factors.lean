import Dense12Pilot
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense12
theorem Cj_as_Rq_1 (l : Fin 8) (j : Fin 48) : Cj l 1 j = ((Rq 1 0 l j : ℚ) : ℝ) := by
  rw [Cj_row_1]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_1 (l : Fin 8) (j : Fin 48) : Rq 1 0 l j =
      (if j = 1 then c0 l else 0) +
      (if j = 5 then c0 l else 0) +
      (if j = 10 then -c1 l else 0) +
      (if j = 15 then c2 l else 0) +
      (if j = 20 then c1 l else 0) +
      (if j = 26 then c0 l else 0) +
      (if j = 28 then -c0 l else 0) +
      (if j = 35 then -c1 l else 0) +
      (if j = 36 then -c2 l else 0) +
      (if j = 43 then -c1 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_1 (z : ℝ) (j : Fin 48) : A48 z 1 j =
      (if j = 1 then pA c0 z else 0) +
      (if j = 5 then pA c0 z else 0) +
      (if j = 10 then -pA c1 z else 0) +
      (if j = 15 then pA c2 z else 0) +
      (if j = 20 then pA c1 z else 0) +
      (if j = 26 then pA c0 z else 0) +
      (if j = 28 then -pA c0 z else 0) +
      (if j = 35 then -pA c1 z else 0) +
      (if j = 36 then -pA c2 z else 0) +
      (if j = 43 then -pA c1 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_1, Rq_sparse_1,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_2 (l : Fin 8) (j : Fin 48) : Cj l 2 j = ((Rq 2 0 l j : ℚ) : ℝ) := by
  rw [Cj_row_2]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_2 (l : Fin 8) (j : Fin 48) : Rq 2 0 l j =
      (if j = 2 then c0 l else 0) +
      (if j = 4 then -c0 l else 0) +
      (if j = 11 then -c1 l else 0) +
      (if j = 12 then -c2 l else 0) +
      (if j = 19 then -c1 l else 0) +
      (if j = 25 then -c0 l else 0) +
      (if j = 29 then -c0 l else 0) +
      (if j = 34 then c1 l else 0) +
      (if j = 39 then -c2 l else 0) +
      (if j = 44 then -c1 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_2 (z : ℝ) (j : Fin 48) : A48 z 2 j =
      (if j = 2 then pA c0 z else 0) +
      (if j = 4 then -pA c0 z else 0) +
      (if j = 11 then -pA c1 z else 0) +
      (if j = 12 then -pA c2 z else 0) +
      (if j = 19 then -pA c1 z else 0) +
      (if j = 25 then -pA c0 z else 0) +
      (if j = 29 then -pA c0 z else 0) +
      (if j = 34 then pA c1 z else 0) +
      (if j = 39 then -pA c2 z else 0) +
      (if j = 44 then -pA c1 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_2, Rq_sparse_2,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_4 (l : Fin 8) (j : Fin 48) : Cj l 4 j = ((Rq 2 1 l j : ℚ) : ℝ) := by
  rw [Cj_row_4]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_4 (l : Fin 8) (j : Fin 48) : Rq 2 1 l j =
      (if j = 2 then -c0 l else 0) +
      (if j = 4 then c0 l else 0) +
      (if j = 11 then c1 l else 0) +
      (if j = 12 then c2 l else 0) +
      (if j = 19 then c1 l else 0) +
      (if j = 25 then c0 l else 0) +
      (if j = 29 then c0 l else 0) +
      (if j = 34 then -c1 l else 0) +
      (if j = 39 then c2 l else 0) +
      (if j = 44 then c1 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_4 (z : ℝ) (j : Fin 48) : A48 z 4 j =
      (if j = 2 then -pA c0 z else 0) +
      (if j = 4 then pA c0 z else 0) +
      (if j = 11 then pA c1 z else 0) +
      (if j = 12 then pA c2 z else 0) +
      (if j = 19 then pA c1 z else 0) +
      (if j = 25 then pA c0 z else 0) +
      (if j = 29 then pA c0 z else 0) +
      (if j = 34 then -pA c1 z else 0) +
      (if j = 39 then pA c2 z else 0) +
      (if j = 44 then pA c1 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_4, Rq_sparse_4,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_5 (l : Fin 8) (j : Fin 48) : Cj l 5 j = ((Rq 1 1 l j : ℚ) : ℝ) := by
  rw [Cj_row_5]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_5 (l : Fin 8) (j : Fin 48) : Rq 1 1 l j =
      (if j = 1 then c0 l else 0) +
      (if j = 5 then c0 l else 0) +
      (if j = 10 then -c1 l else 0) +
      (if j = 15 then c2 l else 0) +
      (if j = 20 then c1 l else 0) +
      (if j = 26 then c0 l else 0) +
      (if j = 28 then -c0 l else 0) +
      (if j = 35 then -c1 l else 0) +
      (if j = 36 then -c2 l else 0) +
      (if j = 43 then -c1 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_5 (z : ℝ) (j : Fin 48) : A48 z 5 j =
      (if j = 1 then pA c0 z else 0) +
      (if j = 5 then pA c0 z else 0) +
      (if j = 10 then -pA c1 z else 0) +
      (if j = 15 then pA c2 z else 0) +
      (if j = 20 then pA c1 z else 0) +
      (if j = 26 then pA c0 z else 0) +
      (if j = 28 then -pA c0 z else 0) +
      (if j = 35 then -pA c1 z else 0) +
      (if j = 36 then -pA c2 z else 0) +
      (if j = 43 then -pA c1 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_5, Rq_sparse_5,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_10 (l : Fin 8) (j : Fin 48) : Cj l 10 j = ((Rq 1 2 l j : ℚ) : ℝ) := by
  rw [Cj_row_10]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_10 (l : Fin 8) (j : Fin 48) : Rq 1 2 l j =
      (if j = 1 then -c1 l else 0) +
      (if j = 5 then -c1 l else 0) +
      (if j = 10 then c3 l else 0) +
      (if j = 15 then -c4 l else 0) +
      (if j = 20 then -c3 l else 0) +
      (if j = 26 then -c1 l else 0) +
      (if j = 28 then c1 l else 0) +
      (if j = 35 then c3 l else 0) +
      (if j = 36 then c4 l else 0) +
      (if j = 43 then c3 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_10 (z : ℝ) (j : Fin 48) : A48 z 10 j =
      (if j = 1 then -pA c1 z else 0) +
      (if j = 5 then -pA c1 z else 0) +
      (if j = 10 then pA c3 z else 0) +
      (if j = 15 then -pA c4 z else 0) +
      (if j = 20 then -pA c3 z else 0) +
      (if j = 26 then -pA c1 z else 0) +
      (if j = 28 then pA c1 z else 0) +
      (if j = 35 then pA c3 z else 0) +
      (if j = 36 then pA c4 z else 0) +
      (if j = 43 then pA c3 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_10, Rq_sparse_10,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_11 (l : Fin 8) (j : Fin 48) : Cj l 11 j = ((Rq 2 2 l j : ℚ) : ℝ) := by
  rw [Cj_row_11]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_11 (l : Fin 8) (j : Fin 48) : Rq 2 2 l j =
      (if j = 2 then -c1 l else 0) +
      (if j = 4 then c1 l else 0) +
      (if j = 11 then c3 l else 0) +
      (if j = 12 then c4 l else 0) +
      (if j = 19 then c3 l else 0) +
      (if j = 25 then c1 l else 0) +
      (if j = 29 then c1 l else 0) +
      (if j = 34 then -c3 l else 0) +
      (if j = 39 then c4 l else 0) +
      (if j = 44 then c3 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_11 (z : ℝ) (j : Fin 48) : A48 z 11 j =
      (if j = 2 then -pA c1 z else 0) +
      (if j = 4 then pA c1 z else 0) +
      (if j = 11 then pA c3 z else 0) +
      (if j = 12 then pA c4 z else 0) +
      (if j = 19 then pA c3 z else 0) +
      (if j = 25 then pA c1 z else 0) +
      (if j = 29 then pA c1 z else 0) +
      (if j = 34 then -pA c3 z else 0) +
      (if j = 39 then pA c4 z else 0) +
      (if j = 44 then pA c3 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_11, Rq_sparse_11,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_15 (l : Fin 8) (j : Fin 48) : Cj l 15 j = ((Rq 1 3 l j : ℚ) : ℝ) := by
  rw [Cj_row_15]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_15 (l : Fin 8) (j : Fin 48) : Rq 1 3 l j =
      (if j = 1 then c2 l else 0) +
      (if j = 5 then c2 l else 0) +
      (if j = 10 then -c4 l else 0) +
      (if j = 15 then c5 l else 0) +
      (if j = 20 then c4 l else 0) +
      (if j = 26 then c2 l else 0) +
      (if j = 28 then -c2 l else 0) +
      (if j = 35 then -c4 l else 0) +
      (if j = 36 then -c5 l else 0) +
      (if j = 43 then -c4 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_15 (z : ℝ) (j : Fin 48) : A48 z 15 j =
      (if j = 1 then pA c2 z else 0) +
      (if j = 5 then pA c2 z else 0) +
      (if j = 10 then -pA c4 z else 0) +
      (if j = 15 then pA c5 z else 0) +
      (if j = 20 then pA c4 z else 0) +
      (if j = 26 then pA c2 z else 0) +
      (if j = 28 then -pA c2 z else 0) +
      (if j = 35 then -pA c4 z else 0) +
      (if j = 36 then -pA c5 z else 0) +
      (if j = 43 then -pA c4 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_15, Rq_sparse_15,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_19 (l : Fin 8) (j : Fin 48) : Cj l 19 j = ((Rq 2 4 l j : ℚ) : ℝ) := by
  rw [Cj_row_19]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_19 (l : Fin 8) (j : Fin 48) : Rq 2 4 l j =
      (if j = 2 then -c1 l else 0) +
      (if j = 4 then c1 l else 0) +
      (if j = 11 then c3 l else 0) +
      (if j = 12 then c4 l else 0) +
      (if j = 19 then c3 l else 0) +
      (if j = 25 then c1 l else 0) +
      (if j = 29 then c1 l else 0) +
      (if j = 34 then -c3 l else 0) +
      (if j = 39 then c4 l else 0) +
      (if j = 44 then c3 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_19 (z : ℝ) (j : Fin 48) : A48 z 19 j =
      (if j = 2 then -pA c1 z else 0) +
      (if j = 4 then pA c1 z else 0) +
      (if j = 11 then pA c3 z else 0) +
      (if j = 12 then pA c4 z else 0) +
      (if j = 19 then pA c3 z else 0) +
      (if j = 25 then pA c1 z else 0) +
      (if j = 29 then pA c1 z else 0) +
      (if j = 34 then -pA c3 z else 0) +
      (if j = 39 then pA c4 z else 0) +
      (if j = 44 then pA c3 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_19, Rq_sparse_19,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_20 (l : Fin 8) (j : Fin 48) : Cj l 20 j = ((Rq 1 4 l j : ℚ) : ℝ) := by
  rw [Cj_row_20]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_20 (l : Fin 8) (j : Fin 48) : Rq 1 4 l j =
      (if j = 1 then c1 l else 0) +
      (if j = 5 then c1 l else 0) +
      (if j = 10 then -c3 l else 0) +
      (if j = 15 then c4 l else 0) +
      (if j = 20 then c3 l else 0) +
      (if j = 26 then c1 l else 0) +
      (if j = 28 then -c1 l else 0) +
      (if j = 35 then -c3 l else 0) +
      (if j = 36 then -c4 l else 0) +
      (if j = 43 then -c3 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_20 (z : ℝ) (j : Fin 48) : A48 z 20 j =
      (if j = 1 then pA c1 z else 0) +
      (if j = 5 then pA c1 z else 0) +
      (if j = 10 then -pA c3 z else 0) +
      (if j = 15 then pA c4 z else 0) +
      (if j = 20 then pA c3 z else 0) +
      (if j = 26 then pA c1 z else 0) +
      (if j = 28 then -pA c1 z else 0) +
      (if j = 35 then -pA c3 z else 0) +
      (if j = 36 then -pA c4 z else 0) +
      (if j = 43 then -pA c3 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_20, Rq_sparse_20,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_25 (l : Fin 8) (j : Fin 48) : Cj l 25 j = ((Rq 2 5 l j : ℚ) : ℝ) := by
  rw [Cj_row_25]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_25 (l : Fin 8) (j : Fin 48) : Rq 2 5 l j =
      (if j = 2 then -c0 l else 0) +
      (if j = 4 then c0 l else 0) +
      (if j = 11 then c1 l else 0) +
      (if j = 12 then c2 l else 0) +
      (if j = 19 then c1 l else 0) +
      (if j = 25 then c0 l else 0) +
      (if j = 29 then c0 l else 0) +
      (if j = 34 then -c1 l else 0) +
      (if j = 39 then c2 l else 0) +
      (if j = 44 then c1 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_25 (z : ℝ) (j : Fin 48) : A48 z 25 j =
      (if j = 2 then -pA c0 z else 0) +
      (if j = 4 then pA c0 z else 0) +
      (if j = 11 then pA c1 z else 0) +
      (if j = 12 then pA c2 z else 0) +
      (if j = 19 then pA c1 z else 0) +
      (if j = 25 then pA c0 z else 0) +
      (if j = 29 then pA c0 z else 0) +
      (if j = 34 then -pA c1 z else 0) +
      (if j = 39 then pA c2 z else 0) +
      (if j = 44 then pA c1 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_25, Rq_sparse_25,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_26 (l : Fin 8) (j : Fin 48) : Cj l 26 j = ((Rq 1 5 l j : ℚ) : ℝ) := by
  rw [Cj_row_26]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_26 (l : Fin 8) (j : Fin 48) : Rq 1 5 l j =
      (if j = 1 then c0 l else 0) +
      (if j = 5 then c0 l else 0) +
      (if j = 10 then -c1 l else 0) +
      (if j = 15 then c2 l else 0) +
      (if j = 20 then c1 l else 0) +
      (if j = 26 then c0 l else 0) +
      (if j = 28 then -c0 l else 0) +
      (if j = 35 then -c1 l else 0) +
      (if j = 36 then -c2 l else 0) +
      (if j = 43 then -c1 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_26 (z : ℝ) (j : Fin 48) : A48 z 26 j =
      (if j = 1 then pA c0 z else 0) +
      (if j = 5 then pA c0 z else 0) +
      (if j = 10 then -pA c1 z else 0) +
      (if j = 15 then pA c2 z else 0) +
      (if j = 20 then pA c1 z else 0) +
      (if j = 26 then pA c0 z else 0) +
      (if j = 28 then -pA c0 z else 0) +
      (if j = 35 then -pA c1 z else 0) +
      (if j = 36 then -pA c2 z else 0) +
      (if j = 43 then -pA c1 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_26, Rq_sparse_26,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_28 (l : Fin 8) (j : Fin 48) : Cj l 28 j = ((Rq 1 6 l j : ℚ) : ℝ) := by
  rw [Cj_row_28]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_28 (l : Fin 8) (j : Fin 48) : Rq 1 6 l j =
      (if j = 1 then -c0 l else 0) +
      (if j = 5 then -c0 l else 0) +
      (if j = 10 then c1 l else 0) +
      (if j = 15 then -c2 l else 0) +
      (if j = 20 then -c1 l else 0) +
      (if j = 26 then -c0 l else 0) +
      (if j = 28 then c0 l else 0) +
      (if j = 35 then c1 l else 0) +
      (if j = 36 then c2 l else 0) +
      (if j = 43 then c1 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_28 (z : ℝ) (j : Fin 48) : A48 z 28 j =
      (if j = 1 then -pA c0 z else 0) +
      (if j = 5 then -pA c0 z else 0) +
      (if j = 10 then pA c1 z else 0) +
      (if j = 15 then -pA c2 z else 0) +
      (if j = 20 then -pA c1 z else 0) +
      (if j = 26 then -pA c0 z else 0) +
      (if j = 28 then pA c0 z else 0) +
      (if j = 35 then pA c1 z else 0) +
      (if j = 36 then pA c2 z else 0) +
      (if j = 43 then pA c1 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_28, Rq_sparse_28,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_29 (l : Fin 8) (j : Fin 48) : Cj l 29 j = ((Rq 2 6 l j : ℚ) : ℝ) := by
  rw [Cj_row_29]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_29 (l : Fin 8) (j : Fin 48) : Rq 2 6 l j =
      (if j = 2 then -c0 l else 0) +
      (if j = 4 then c0 l else 0) +
      (if j = 11 then c1 l else 0) +
      (if j = 12 then c2 l else 0) +
      (if j = 19 then c1 l else 0) +
      (if j = 25 then c0 l else 0) +
      (if j = 29 then c0 l else 0) +
      (if j = 34 then -c1 l else 0) +
      (if j = 39 then c2 l else 0) +
      (if j = 44 then c1 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_29 (z : ℝ) (j : Fin 48) : A48 z 29 j =
      (if j = 2 then -pA c0 z else 0) +
      (if j = 4 then pA c0 z else 0) +
      (if j = 11 then pA c1 z else 0) +
      (if j = 12 then pA c2 z else 0) +
      (if j = 19 then pA c1 z else 0) +
      (if j = 25 then pA c0 z else 0) +
      (if j = 29 then pA c0 z else 0) +
      (if j = 34 then -pA c1 z else 0) +
      (if j = 39 then pA c2 z else 0) +
      (if j = 44 then pA c1 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_29, Rq_sparse_29,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_34 (l : Fin 8) (j : Fin 48) : Cj l 34 j = ((Rq 2 7 l j : ℚ) : ℝ) := by
  rw [Cj_row_34]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_34 (l : Fin 8) (j : Fin 48) : Rq 2 7 l j =
      (if j = 2 then c1 l else 0) +
      (if j = 4 then -c1 l else 0) +
      (if j = 11 then -c3 l else 0) +
      (if j = 12 then -c4 l else 0) +
      (if j = 19 then -c3 l else 0) +
      (if j = 25 then -c1 l else 0) +
      (if j = 29 then -c1 l else 0) +
      (if j = 34 then c3 l else 0) +
      (if j = 39 then -c4 l else 0) +
      (if j = 44 then -c3 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_34 (z : ℝ) (j : Fin 48) : A48 z 34 j =
      (if j = 2 then pA c1 z else 0) +
      (if j = 4 then -pA c1 z else 0) +
      (if j = 11 then -pA c3 z else 0) +
      (if j = 12 then -pA c4 z else 0) +
      (if j = 19 then -pA c3 z else 0) +
      (if j = 25 then -pA c1 z else 0) +
      (if j = 29 then -pA c1 z else 0) +
      (if j = 34 then pA c3 z else 0) +
      (if j = 39 then -pA c4 z else 0) +
      (if j = 44 then -pA c3 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_34, Rq_sparse_34,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_35 (l : Fin 8) (j : Fin 48) : Cj l 35 j = ((Rq 1 7 l j : ℚ) : ℝ) := by
  rw [Cj_row_35]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_35 (l : Fin 8) (j : Fin 48) : Rq 1 7 l j =
      (if j = 1 then -c1 l else 0) +
      (if j = 5 then -c1 l else 0) +
      (if j = 10 then c3 l else 0) +
      (if j = 15 then -c4 l else 0) +
      (if j = 20 then -c3 l else 0) +
      (if j = 26 then -c1 l else 0) +
      (if j = 28 then c1 l else 0) +
      (if j = 35 then c3 l else 0) +
      (if j = 36 then c4 l else 0) +
      (if j = 43 then c3 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_35 (z : ℝ) (j : Fin 48) : A48 z 35 j =
      (if j = 1 then -pA c1 z else 0) +
      (if j = 5 then -pA c1 z else 0) +
      (if j = 10 then pA c3 z else 0) +
      (if j = 15 then -pA c4 z else 0) +
      (if j = 20 then -pA c3 z else 0) +
      (if j = 26 then -pA c1 z else 0) +
      (if j = 28 then pA c1 z else 0) +
      (if j = 35 then pA c3 z else 0) +
      (if j = 36 then pA c4 z else 0) +
      (if j = 43 then pA c3 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_35, Rq_sparse_35,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_36 (l : Fin 8) (j : Fin 48) : Cj l 36 j = ((Rq 1 8 l j : ℚ) : ℝ) := by
  rw [Cj_row_36]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_36 (l : Fin 8) (j : Fin 48) : Rq 1 8 l j =
      (if j = 1 then -c2 l else 0) +
      (if j = 5 then -c2 l else 0) +
      (if j = 10 then c4 l else 0) +
      (if j = 15 then -c5 l else 0) +
      (if j = 20 then -c4 l else 0) +
      (if j = 26 then -c2 l else 0) +
      (if j = 28 then c2 l else 0) +
      (if j = 35 then c4 l else 0) +
      (if j = 36 then c5 l else 0) +
      (if j = 43 then c4 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_36 (z : ℝ) (j : Fin 48) : A48 z 36 j =
      (if j = 1 then -pA c2 z else 0) +
      (if j = 5 then -pA c2 z else 0) +
      (if j = 10 then pA c4 z else 0) +
      (if j = 15 then -pA c5 z else 0) +
      (if j = 20 then -pA c4 z else 0) +
      (if j = 26 then -pA c2 z else 0) +
      (if j = 28 then pA c2 z else 0) +
      (if j = 35 then pA c4 z else 0) +
      (if j = 36 then pA c5 z else 0) +
      (if j = 43 then pA c4 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_36, Rq_sparse_36,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]
theorem B48_row_36 (z : ℝ) (j : Fin 48) : B48 z 36 j =
      (if j = 1 then -pB c2 z else 0) +
      (if j = 5 then -pB c2 z else 0) +
      (if j = 10 then pB c4 z else 0) +
      (if j = 15 then -pB c5 z else 0) +
      (if j = 20 then -pB c4 z else 0) +
      (if j = 26 then -pB c2 z else 0) +
      (if j = 28 then pB c2 z else 0) +
      (if j = 35 then pB c4 z else 0) +
      (if j = 36 then pB c5 z else 0) +
      (if j = 43 then pB c4 z else 0) := by
  unfold B48 pB
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_36, Rq_sparse_36,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_39 (l : Fin 8) (j : Fin 48) : Cj l 39 j = ((Rq 2 8 l j : ℚ) : ℝ) := by
  rw [Cj_row_39]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_39 (l : Fin 8) (j : Fin 48) : Rq 2 8 l j =
      (if j = 2 then -c2 l else 0) +
      (if j = 4 then c2 l else 0) +
      (if j = 11 then c4 l else 0) +
      (if j = 12 then c5 l else 0) +
      (if j = 19 then c4 l else 0) +
      (if j = 25 then c2 l else 0) +
      (if j = 29 then c2 l else 0) +
      (if j = 34 then -c4 l else 0) +
      (if j = 39 then c5 l else 0) +
      (if j = 44 then c4 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_39 (z : ℝ) (j : Fin 48) : A48 z 39 j =
      (if j = 2 then -pA c2 z else 0) +
      (if j = 4 then pA c2 z else 0) +
      (if j = 11 then pA c4 z else 0) +
      (if j = 12 then pA c5 z else 0) +
      (if j = 19 then pA c4 z else 0) +
      (if j = 25 then pA c2 z else 0) +
      (if j = 29 then pA c2 z else 0) +
      (if j = 34 then -pA c4 z else 0) +
      (if j = 39 then pA c5 z else 0) +
      (if j = 44 then pA c4 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_39, Rq_sparse_39,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_43 (l : Fin 8) (j : Fin 48) : Cj l 43 j = ((Rq 1 9 l j : ℚ) : ℝ) := by
  rw [Cj_row_43]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_43 (l : Fin 8) (j : Fin 48) : Rq 1 9 l j =
      (if j = 1 then -c1 l else 0) +
      (if j = 5 then -c1 l else 0) +
      (if j = 10 then c3 l else 0) +
      (if j = 15 then -c4 l else 0) +
      (if j = 20 then -c3 l else 0) +
      (if j = 26 then -c1 l else 0) +
      (if j = 28 then c1 l else 0) +
      (if j = 35 then c3 l else 0) +
      (if j = 36 then c4 l else 0) +
      (if j = 43 then c3 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_43 (z : ℝ) (j : Fin 48) : A48 z 43 j =
      (if j = 1 then -pA c1 z else 0) +
      (if j = 5 then -pA c1 z else 0) +
      (if j = 10 then pA c3 z else 0) +
      (if j = 15 then -pA c4 z else 0) +
      (if j = 20 then -pA c3 z else 0) +
      (if j = 26 then -pA c1 z else 0) +
      (if j = 28 then pA c1 z else 0) +
      (if j = 35 then pA c3 z else 0) +
      (if j = 36 then pA c4 z else 0) +
      (if j = 43 then pA c3 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_43, Rq_sparse_43,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem Cj_as_Rq_44 (l : Fin 8) (j : Fin 48) : Cj l 44 j = ((Rq 2 9 l j : ℚ) : ℝ) := by
  rw [Cj_row_44]
  unfold Rq
  split_ifs <;> simp only [Rat.cast_zero]
theorem Rq_sparse_44 (l : Fin 8) (j : Fin 48) : Rq 2 9 l j =
      (if j = 2 then -c1 l else 0) +
      (if j = 4 then c1 l else 0) +
      (if j = 11 then c3 l else 0) +
      (if j = 12 then c4 l else 0) +
      (if j = 19 then c3 l else 0) +
      (if j = 25 then c1 l else 0) +
      (if j = 29 then c1 l else 0) +
      (if j = 34 then -c3 l else 0) +
      (if j = 39 then c4 l else 0) +
      (if j = 44 then c3 l else 0) := by
  revert l j; decide +kernel
theorem A48_row_44 (z : ℝ) (j : Fin 48) : A48 z 44 j =
      (if j = 2 then -pA c1 z else 0) +
      (if j = 4 then pA c1 z else 0) +
      (if j = 11 then pA c3 z else 0) +
      (if j = 12 then pA c4 z else 0) +
      (if j = 19 then pA c3 z else 0) +
      (if j = 25 then pA c1 z else 0) +
      (if j = 29 then pA c1 z else 0) +
      (if j = 34 then -pA c3 z else 0) +
      (if j = 39 then pA c4 z else 0) +
      (if j = 44 then pA c3 z else 0) := by
  unfold A48 pA
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Cj_as_Rq_44, Rq_sparse_44,
    Rat.cast_add, mul_add, Finset.sum_add_distrib, sum8_ite_pos, sum8_ite_neg,
    Rat.cast_neg, mul_neg, Finset.sum_neg_distrib]

end Dense12
