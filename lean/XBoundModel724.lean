import XPolynomial724
import XCertificate724
import NormProbe724
import ModelFieldDeriv722
import BochnerModel721
set_option autoImplicit false
noncomputable section
namespace KWXBoundModel724
open KWKerRealSourceBindCore717 KWKerRealDomain722 KWModelFieldDeriv722

theorem entry_block_0_0 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (0, i) (0, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_0_0 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (0,i) (0,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_0_1 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (0, i) (1, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_0_1 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (0,i) (1,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_1 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_2 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_0_2 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (0, i) (2, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_0_2 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (0,i) (2,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_0_3 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (0, i) (3, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_0_3 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (0,i) (3,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_3 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_4 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_0_4 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (0, i) (4, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_0_4 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (0,i) (4,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_5 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_6 q hq
    · exact polynomial_bound_7 q hq
    · exact polynomial_bound_8 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_0_5 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (0, i) (5, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_0_5 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (0,i) (5,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_8 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_5 q hq
    · exact polynomial_bound_6 q hq
    · exact polynomial_bound_7 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_0_6 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (0, i) (6, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_0_6 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (0,i) (6,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_9 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_10 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_0_7 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (0, i) (7, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_0_7 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (0,i) (7,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_1_0 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (1, i) (0, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_1_0 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (1,i) (0,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_2 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_1 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_1_1 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (1, i) (1, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_1_1 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (1,i) (1,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_1_2 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (1, i) (2, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_1_2 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (1,i) (2,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_1_3 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (1, i) (3, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_1_3 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (1,i) (3,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_9 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_10 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_1_4 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (1, i) (4, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_1_4 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (1,i) (4,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_8 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_5 q hq
    · exact polynomial_bound_6 q hq
    · exact polynomial_bound_7 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_1_5 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (1, i) (5, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_1_5 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (1,i) (5,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_7 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_8 q hq
    · exact polynomial_bound_5 q hq
    · exact polynomial_bound_6 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_1_6 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (1, i) (6, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_1_6 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (1,i) (6,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_4 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_3 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_1_7 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (1, i) (7, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_1_7 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (1,i) (7,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_2_0 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (2, i) (0, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_2_0 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (2,i) (0,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_2_1 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (2, i) (1, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_2_1 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (2,i) (1,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_2_2 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (2, i) (2, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_2_2 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (2,i) (2,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_2_3 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (2, i) (3, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_2_3 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (2,i) (3,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_2_4 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (2, i) (4, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_2_4 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (2,i) (4,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_2_5 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (2, i) (5, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_2_5 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (2,i) (5,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_2_6 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (2, i) (6, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_2_6 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (2,i) (6,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_2_7 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (2, i) (7, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_2_7 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (2,i) (7,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_3_0 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (3, i) (0, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_3_0 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (3,i) (0,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_4 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_3 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_3_1 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (3, i) (1, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_3_1 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (3,i) (1,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_10 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_9 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_3_2 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (3, i) (2, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_3_2 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (3,i) (2,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_3_3 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (3, i) (3, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_3_3 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (3,i) (3,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_3_4 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (3, i) (4, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_3_4 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (3,i) (4,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_11 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_12 q hq
    · exact polynomial_bound_13 q hq
    · exact polynomial_bound_14 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_3_5 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (3, i) (5, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_3_5 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (3,i) (5,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_14 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_11 q hq
    · exact polynomial_bound_12 q hq
    · exact polynomial_bound_13 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_3_6 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (3, i) (6, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_3_6 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (3,i) (6,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_15 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_16 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_3_7 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (3, i) (7, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_3_7 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (3,i) (7,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_4_0 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (4, i) (0, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_4_0 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (4,i) (0,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_7 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_8 q hq
    · exact polynomial_bound_5 q hq
    · exact polynomial_bound_6 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_4_1 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (4, i) (1, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_4_1 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (4,i) (1,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_6 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_7 q hq
    · exact polynomial_bound_8 q hq
    · exact polynomial_bound_5 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_4_2 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (4, i) (2, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_4_2 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (4,i) (2,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_4_3 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (4, i) (3, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_4_3 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (4,i) (3,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_13 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_14 q hq
    · exact polynomial_bound_11 q hq
    · exact polynomial_bound_12 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_4_4 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (4, i) (4, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_4_4 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (4,i) (4,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_4_5 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (4, i) (5, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_4_5 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (4,i) (5,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_17 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_18 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_4_6 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (4, i) (6, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_4_6 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (4,i) (6,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_14 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_11 q hq
    · exact polynomial_bound_12 q hq
    · exact polynomial_bound_13 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_4_7 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (4, i) (7, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_4_7 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (4,i) (7,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_5_0 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (5, i) (0, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_5_0 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (5,i) (0,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_6 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_7 q hq
    · exact polynomial_bound_8 q hq
    · exact polynomial_bound_5 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_5_1 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (5, i) (1, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_5_1 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (5,i) (1,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_5 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_6 q hq
    · exact polynomial_bound_7 q hq
    · exact polynomial_bound_8 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_5_2 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (5, i) (2, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_5_2 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (5,i) (2,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_5_3 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (5, i) (3, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_5_3 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (5,i) (3,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_12 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_13 q hq
    · exact polynomial_bound_14 q hq
    · exact polynomial_bound_11 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_5_4 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (5, i) (4, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_5_4 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (5,i) (4,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_18 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_17 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_5_5 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (5, i) (5, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_5_5 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (5,i) (5,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_5_6 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (5, i) (6, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_5_6 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (5,i) (6,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_13 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_14 q hq
    · exact polynomial_bound_11 q hq
    · exact polynomial_bound_12 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_5_7 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (5, i) (7, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_5_7 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (5,i) (7,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_6_0 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (6, i) (0, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_6_0 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (6,i) (0,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_10 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_9 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_6_1 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (6, i) (1, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_6_1 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (6,i) (1,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_3 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_4 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_6_2 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (6, i) (2, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_6_2 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (6,i) (2,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_6_3 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (6, i) (3, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_6_3 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (6,i) (3,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_16 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_15 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_6_4 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (6, i) (4, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_6_4 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (6,i) (4,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_12 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_13 q hq
    · exact polynomial_bound_14 q hq
    · exact polynomial_bound_11 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_6_5 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (6, i) (5, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_6_5 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (6,i) (5,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_11 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_12 q hq
    · exact polynomial_bound_13 q hq
    · exact polynomial_bound_14 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_6_6 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (6, i) (6, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_6_6 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (6,i) (6,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_6_7 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (6, i) (7, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_6_7 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (6,i) (7,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_7_0 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (7, i) (0, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_7_0 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (7,i) (0,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_7_1 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (7, i) (1, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_7_1 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (7,i) (1,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_7_2 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (7, i) (2, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_7_2 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (7,i) (2,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_7_3 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (7, i) (3, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_7_3 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (7,i) (3,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_7_4 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (7, i) (4, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_7_4 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (7,i) (4,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_7_5 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (7, i) (5, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_7_5 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (7,i) (5,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_7_6 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (7, i) (6, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_7_6 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (7,i) (6,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_block_7_7 (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    |Xmatrix q (7, i) (7, j)| ≤ 24 / (q 2)^2 := by
  have hh := scaled_block_7_7 q hq i j
  have hs : |(q 2)^2 * modelQ q ^ 2 * Xmatrix q (7,i) (7,j)| ≤ 24 * modelQ q ^ 2 := by
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
    · exact polynomial_bound_0 q hq
  rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have hQ : 0 < modelQ q ^ 2 := sq_pos_of_pos (modelQ_pos q hq)
  apply (mul_le_mul_right hQ).mp
  convert hs using 1 <;> ring

theorem entry_bound (q : Space) (hq : 0 < q 2) (r c : Fin 8 × Fin 3) :
    |Xmatrix q r c| ≤ 24 / (q 2)^2 := by
  rcases r with ⟨r,i⟩
  rcases c with ⟨c,j⟩
  fin_cases r <;> fin_cases c
  · exact entry_block_0_0 q hq i j
  · exact entry_block_0_1 q hq i j
  · exact entry_block_0_2 q hq i j
  · exact entry_block_0_3 q hq i j
  · exact entry_block_0_4 q hq i j
  · exact entry_block_0_5 q hq i j
  · exact entry_block_0_6 q hq i j
  · exact entry_block_0_7 q hq i j
  · exact entry_block_1_0 q hq i j
  · exact entry_block_1_1 q hq i j
  · exact entry_block_1_2 q hq i j
  · exact entry_block_1_3 q hq i j
  · exact entry_block_1_4 q hq i j
  · exact entry_block_1_5 q hq i j
  · exact entry_block_1_6 q hq i j
  · exact entry_block_1_7 q hq i j
  · exact entry_block_2_0 q hq i j
  · exact entry_block_2_1 q hq i j
  · exact entry_block_2_2 q hq i j
  · exact entry_block_2_3 q hq i j
  · exact entry_block_2_4 q hq i j
  · exact entry_block_2_5 q hq i j
  · exact entry_block_2_6 q hq i j
  · exact entry_block_2_7 q hq i j
  · exact entry_block_3_0 q hq i j
  · exact entry_block_3_1 q hq i j
  · exact entry_block_3_2 q hq i j
  · exact entry_block_3_3 q hq i j
  · exact entry_block_3_4 q hq i j
  · exact entry_block_3_5 q hq i j
  · exact entry_block_3_6 q hq i j
  · exact entry_block_3_7 q hq i j
  · exact entry_block_4_0 q hq i j
  · exact entry_block_4_1 q hq i j
  · exact entry_block_4_2 q hq i j
  · exact entry_block_4_3 q hq i j
  · exact entry_block_4_4 q hq i j
  · exact entry_block_4_5 q hq i j
  · exact entry_block_4_6 q hq i j
  · exact entry_block_4_7 q hq i j
  · exact entry_block_5_0 q hq i j
  · exact entry_block_5_1 q hq i j
  · exact entry_block_5_2 q hq i j
  · exact entry_block_5_3 q hq i j
  · exact entry_block_5_4 q hq i j
  · exact entry_block_5_5 q hq i j
  · exact entry_block_5_6 q hq i j
  · exact entry_block_5_7 q hq i j
  · exact entry_block_6_0 q hq i j
  · exact entry_block_6_1 q hq i j
  · exact entry_block_6_2 q hq i j
  · exact entry_block_6_3 q hq i j
  · exact entry_block_6_4 q hq i j
  · exact entry_block_6_5 q hq i j
  · exact entry_block_6_6 q hq i j
  · exact entry_block_6_7 q hq i j
  · exact entry_block_7_0 q hq i j
  · exact entry_block_7_1 q hq i j
  · exact entry_block_7_2 q hq i j
  · exact entry_block_7_3 q hq i j
  · exact entry_block_7_4 q hq i j
  · exact entry_block_7_5 q hq i j
  · exact entry_block_7_6 q hq i j
  · exact entry_block_7_7 q hq i j

theorem xop_norm_le (q : Space) (hq : 0 < q 2) :
    ‖KWBochnerModel721.Xop q‖ ≤ 576 / (q 2) ^ 2 := by
  have h := norm_from_entries q (24 / (q 2)^2) (by positivity) (entry_bound q hq)
  convert h using 1 <;> ring

theorem xBound : KWBochnerModel721.XBound := ⟨576, by norm_num, xop_norm_le⟩

end KWXBoundModel724
