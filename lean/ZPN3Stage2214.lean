import ZPN3Stage1214
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
open ZPN209
namespace ZPN3Rows214
theorem gram_row_11_col_0 (h r : ℝ) : ZPN209.gram h r 11 (0 : Fin 24) = tab_gram_row11 h r 0 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_1 (h r : ℝ) : ZPN209.gram h r 11 (1 : Fin 24) = tab_gram_row11 h r 1 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_2 (h r : ℝ) : ZPN209.gram h r 11 (2 : Fin 24) = tab_gram_row11 h r 2 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_3 (h r : ℝ) : ZPN209.gram h r 11 (3 : Fin 24) = tab_gram_row11 h r 3 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_4 (h r : ℝ) : ZPN209.gram h r 11 (4 : Fin 24) = tab_gram_row11 h r 4 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_5 (h r : ℝ) : ZPN209.gram h r 11 (5 : Fin 24) = tab_gram_row11 h r 5 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_6 (h r : ℝ) : ZPN209.gram h r 11 (6 : Fin 24) = tab_gram_row11 h r 6 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_7 (h r : ℝ) : ZPN209.gram h r 11 (7 : Fin 24) = tab_gram_row11 h r 7 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_8 (h r : ℝ) : ZPN209.gram h r 11 (8 : Fin 24) = tab_gram_row11 h r 8 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_9 (h r : ℝ) : ZPN209.gram h r 11 (9 : Fin 24) = tab_gram_row11 h r 9 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_10 (h r : ℝ) : ZPN209.gram h r 11 (10 : Fin 24) = tab_gram_row11 h r 10 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_11 (h r : ℝ) : ZPN209.gram h r 11 (11 : Fin 24) = tab_gram_row11 h r 11 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_12 (h r : ℝ) : ZPN209.gram h r 11 (12 : Fin 24) = tab_gram_row11 h r 12 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_13 (h r : ℝ) : ZPN209.gram h r 11 (13 : Fin 24) = tab_gram_row11 h r 13 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_14 (h r : ℝ) : ZPN209.gram h r 11 (14 : Fin 24) = tab_gram_row11 h r 14 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_15 (h r : ℝ) : ZPN209.gram h r 11 (15 : Fin 24) = tab_gram_row11 h r 15 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_16 (h r : ℝ) : ZPN209.gram h r 11 (16 : Fin 24) = tab_gram_row11 h r 16 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_17 (h r : ℝ) : ZPN209.gram h r 11 (17 : Fin 24) = tab_gram_row11 h r 17 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_18 (h r : ℝ) : ZPN209.gram h r 11 (18 : Fin 24) = tab_gram_row11 h r 18 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_19 (h r : ℝ) : ZPN209.gram h r 11 (19 : Fin 24) = tab_gram_row11 h r 19 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_20 (h r : ℝ) : ZPN209.gram h r 11 (20 : Fin 24) = tab_gram_row11 h r 20 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_21 (h r : ℝ) : ZPN209.gram h r 11 (21 : Fin 24) = tab_gram_row11 h r 21 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_22 (h r : ℝ) : ZPN209.gram h r 11 (22 : Fin 24) = tab_gram_row11 h r 22 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11_col_23 (h r : ℝ) : ZPN209.gram h r 11 (23 : Fin 24) = tab_gram_row11 h r 23 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row11, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_11 (h r : ℝ) (j : Fin 24) : ZPN209.gram h r 11 j = tab_gram_row11 h r j := by
  fin_cases j
  · exact gram_row_11_col_0 h r
  · exact gram_row_11_col_1 h r
  · exact gram_row_11_col_2 h r
  · exact gram_row_11_col_3 h r
  · exact gram_row_11_col_4 h r
  · exact gram_row_11_col_5 h r
  · exact gram_row_11_col_6 h r
  · exact gram_row_11_col_7 h r
  · exact gram_row_11_col_8 h r
  · exact gram_row_11_col_9 h r
  · exact gram_row_11_col_10 h r
  · exact gram_row_11_col_11 h r
  · exact gram_row_11_col_12 h r
  · exact gram_row_11_col_13 h r
  · exact gram_row_11_col_14 h r
  · exact gram_row_11_col_15 h r
  · exact gram_row_11_col_16 h r
  · exact gram_row_11_col_17 h r
  · exact gram_row_11_col_18 h r
  · exact gram_row_11_col_19 h r
  · exact gram_row_11_col_20 h r
  · exact gram_row_11_col_21 h r
  · exact gram_row_11_col_22 h r
  · exact gram_row_11_col_23 h r

theorem xyl_row_11_col_0 (h r : ℝ) : ZPN209.xyl h r 11 (0 : Fin 24) = tab_xyl_row11 h r 0 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_1 (h r : ℝ) : ZPN209.xyl h r 11 (1 : Fin 24) = tab_xyl_row11 h r 1 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_2 (h r : ℝ) : ZPN209.xyl h r 11 (2 : Fin 24) = tab_xyl_row11 h r 2 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_3 (h r : ℝ) : ZPN209.xyl h r 11 (3 : Fin 24) = tab_xyl_row11 h r 3 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_4 (h r : ℝ) : ZPN209.xyl h r 11 (4 : Fin 24) = tab_xyl_row11 h r 4 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_5 (h r : ℝ) : ZPN209.xyl h r 11 (5 : Fin 24) = tab_xyl_row11 h r 5 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_6 (h r : ℝ) : ZPN209.xyl h r 11 (6 : Fin 24) = tab_xyl_row11 h r 6 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_7 (h r : ℝ) : ZPN209.xyl h r 11 (7 : Fin 24) = tab_xyl_row11 h r 7 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_8 (h r : ℝ) : ZPN209.xyl h r 11 (8 : Fin 24) = tab_xyl_row11 h r 8 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_9 (h r : ℝ) : ZPN209.xyl h r 11 (9 : Fin 24) = tab_xyl_row11 h r 9 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_10 (h r : ℝ) : ZPN209.xyl h r 11 (10 : Fin 24) = tab_xyl_row11 h r 10 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_11 (h r : ℝ) : ZPN209.xyl h r 11 (11 : Fin 24) = tab_xyl_row11 h r 11 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_12 (h r : ℝ) : ZPN209.xyl h r 11 (12 : Fin 24) = tab_xyl_row11 h r 12 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_13 (h r : ℝ) : ZPN209.xyl h r 11 (13 : Fin 24) = tab_xyl_row11 h r 13 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_14 (h r : ℝ) : ZPN209.xyl h r 11 (14 : Fin 24) = tab_xyl_row11 h r 14 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_15 (h r : ℝ) : ZPN209.xyl h r 11 (15 : Fin 24) = tab_xyl_row11 h r 15 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_16 (h r : ℝ) : ZPN209.xyl h r 11 (16 : Fin 24) = tab_xyl_row11 h r 16 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_17 (h r : ℝ) : ZPN209.xyl h r 11 (17 : Fin 24) = tab_xyl_row11 h r 17 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_18 (h r : ℝ) : ZPN209.xyl h r 11 (18 : Fin 24) = tab_xyl_row11 h r 18 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_19 (h r : ℝ) : ZPN209.xyl h r 11 (19 : Fin 24) = tab_xyl_row11 h r 19 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_20 (h r : ℝ) : ZPN209.xyl h r 11 (20 : Fin 24) = tab_xyl_row11 h r 20 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_21 (h r : ℝ) : ZPN209.xyl h r 11 (21 : Fin 24) = tab_xyl_row11 h r 21 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_22 (h r : ℝ) : ZPN209.xyl h r 11 (22 : Fin 24) = tab_xyl_row11 h r 22 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11_col_23 (h r : ℝ) : ZPN209.xyl h r 11 (23 : Fin 24) = tab_xyl_row11 h r 23 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.yl_row_2]
  norm_num [tab_xyl_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_yl, ZPN209.tab_yl_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_11 (h r : ℝ) (j : Fin 24) : ZPN209.xyl h r 11 j = tab_xyl_row11 h r j := by
  fin_cases j
  · exact xyl_row_11_col_0 h r
  · exact xyl_row_11_col_1 h r
  · exact xyl_row_11_col_2 h r
  · exact xyl_row_11_col_3 h r
  · exact xyl_row_11_col_4 h r
  · exact xyl_row_11_col_5 h r
  · exact xyl_row_11_col_6 h r
  · exact xyl_row_11_col_7 h r
  · exact xyl_row_11_col_8 h r
  · exact xyl_row_11_col_9 h r
  · exact xyl_row_11_col_10 h r
  · exact xyl_row_11_col_11 h r
  · exact xyl_row_11_col_12 h r
  · exact xyl_row_11_col_13 h r
  · exact xyl_row_11_col_14 h r
  · exact xyl_row_11_col_15 h r
  · exact xyl_row_11_col_16 h r
  · exact xyl_row_11_col_17 h r
  · exact xyl_row_11_col_18 h r
  · exact xyl_row_11_col_19 h r
  · exact xyl_row_11_col_20 h r
  · exact xyl_row_11_col_21 h r
  · exact xyl_row_11_col_22 h r
  · exact xyl_row_11_col_23 h r

theorem xtx_row_11_col_0 (h r : ℝ) : ZPN209.xtx h r 11 (0 : Fin 24) = tab_xtx_row11 h r 0 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_1 (h r : ℝ) : ZPN209.xtx h r 11 (1 : Fin 24) = tab_xtx_row11 h r 1 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_2 (h r : ℝ) : ZPN209.xtx h r 11 (2 : Fin 24) = tab_xtx_row11 h r 2 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_3 (h r : ℝ) : ZPN209.xtx h r 11 (3 : Fin 24) = tab_xtx_row11 h r 3 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_4 (h r : ℝ) : ZPN209.xtx h r 11 (4 : Fin 24) = tab_xtx_row11 h r 4 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_5 (h r : ℝ) : ZPN209.xtx h r 11 (5 : Fin 24) = tab_xtx_row11 h r 5 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_6 (h r : ℝ) : ZPN209.xtx h r 11 (6 : Fin 24) = tab_xtx_row11 h r 6 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_7 (h r : ℝ) : ZPN209.xtx h r 11 (7 : Fin 24) = tab_xtx_row11 h r 7 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_8 (h r : ℝ) : ZPN209.xtx h r 11 (8 : Fin 24) = tab_xtx_row11 h r 8 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_9 (h r : ℝ) : ZPN209.xtx h r 11 (9 : Fin 24) = tab_xtx_row11 h r 9 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_10 (h r : ℝ) : ZPN209.xtx h r 11 (10 : Fin 24) = tab_xtx_row11 h r 10 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_11 (h r : ℝ) : ZPN209.xtx h r 11 (11 : Fin 24) = tab_xtx_row11 h r 11 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_12 (h r : ℝ) : ZPN209.xtx h r 11 (12 : Fin 24) = tab_xtx_row11 h r 12 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_13 (h r : ℝ) : ZPN209.xtx h r 11 (13 : Fin 24) = tab_xtx_row11 h r 13 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_14 (h r : ℝ) : ZPN209.xtx h r 11 (14 : Fin 24) = tab_xtx_row11 h r 14 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_15 (h r : ℝ) : ZPN209.xtx h r 11 (15 : Fin 24) = tab_xtx_row11 h r 15 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_16 (h r : ℝ) : ZPN209.xtx h r 11 (16 : Fin 24) = tab_xtx_row11 h r 16 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_17 (h r : ℝ) : ZPN209.xtx h r 11 (17 : Fin 24) = tab_xtx_row11 h r 17 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_18 (h r : ℝ) : ZPN209.xtx h r 11 (18 : Fin 24) = tab_xtx_row11 h r 18 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_19 (h r : ℝ) : ZPN209.xtx h r 11 (19 : Fin 24) = tab_xtx_row11 h r 19 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_20 (h r : ℝ) : ZPN209.xtx h r 11 (20 : Fin 24) = tab_xtx_row11 h r 20 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_21 (h r : ℝ) : ZPN209.xtx h r 11 (21 : Fin 24) = tab_xtx_row11 h r 21 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_22 (h r : ℝ) : ZPN209.xtx h r 11 (22 : Fin 24) = tab_xtx_row11 h r 22 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11_col_23 (h r : ℝ) : ZPN209.xtx h r 11 (23 : Fin 24) = tab_xtx_row11 h r 23 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tx_row_2]
  norm_num [tab_xtx_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tx, ZPN209.tab_tx_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_11 (h r : ℝ) (j : Fin 24) : ZPN209.xtx h r 11 j = tab_xtx_row11 h r j := by
  fin_cases j
  · exact xtx_row_11_col_0 h r
  · exact xtx_row_11_col_1 h r
  · exact xtx_row_11_col_2 h r
  · exact xtx_row_11_col_3 h r
  · exact xtx_row_11_col_4 h r
  · exact xtx_row_11_col_5 h r
  · exact xtx_row_11_col_6 h r
  · exact xtx_row_11_col_7 h r
  · exact xtx_row_11_col_8 h r
  · exact xtx_row_11_col_9 h r
  · exact xtx_row_11_col_10 h r
  · exact xtx_row_11_col_11 h r
  · exact xtx_row_11_col_12 h r
  · exact xtx_row_11_col_13 h r
  · exact xtx_row_11_col_14 h r
  · exact xtx_row_11_col_15 h r
  · exact xtx_row_11_col_16 h r
  · exact xtx_row_11_col_17 h r
  · exact xtx_row_11_col_18 h r
  · exact xtx_row_11_col_19 h r
  · exact xtx_row_11_col_20 h r
  · exact xtx_row_11_col_21 h r
  · exact xtx_row_11_col_22 h r
  · exact xtx_row_11_col_23 h r

theorem xtt_row_11_col_0 (h r : ℝ) : ZPN209.xtt h r 11 (0 : Fin 24) = tab_xtt_row11 h r 0 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_1 (h r : ℝ) : ZPN209.xtt h r 11 (1 : Fin 24) = tab_xtt_row11 h r 1 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_2 (h r : ℝ) : ZPN209.xtt h r 11 (2 : Fin 24) = tab_xtt_row11 h r 2 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_3 (h r : ℝ) : ZPN209.xtt h r 11 (3 : Fin 24) = tab_xtt_row11 h r 3 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_4 (h r : ℝ) : ZPN209.xtt h r 11 (4 : Fin 24) = tab_xtt_row11 h r 4 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_5 (h r : ℝ) : ZPN209.xtt h r 11 (5 : Fin 24) = tab_xtt_row11 h r 5 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_6 (h r : ℝ) : ZPN209.xtt h r 11 (6 : Fin 24) = tab_xtt_row11 h r 6 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_7 (h r : ℝ) : ZPN209.xtt h r 11 (7 : Fin 24) = tab_xtt_row11 h r 7 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_8 (h r : ℝ) : ZPN209.xtt h r 11 (8 : Fin 24) = tab_xtt_row11 h r 8 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_9 (h r : ℝ) : ZPN209.xtt h r 11 (9 : Fin 24) = tab_xtt_row11 h r 9 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_10 (h r : ℝ) : ZPN209.xtt h r 11 (10 : Fin 24) = tab_xtt_row11 h r 10 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_11 (h r : ℝ) : ZPN209.xtt h r 11 (11 : Fin 24) = tab_xtt_row11 h r 11 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_12 (h r : ℝ) : ZPN209.xtt h r 11 (12 : Fin 24) = tab_xtt_row11 h r 12 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_13 (h r : ℝ) : ZPN209.xtt h r 11 (13 : Fin 24) = tab_xtt_row11 h r 13 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_14 (h r : ℝ) : ZPN209.xtt h r 11 (14 : Fin 24) = tab_xtt_row11 h r 14 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_15 (h r : ℝ) : ZPN209.xtt h r 11 (15 : Fin 24) = tab_xtt_row11 h r 15 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_16 (h r : ℝ) : ZPN209.xtt h r 11 (16 : Fin 24) = tab_xtt_row11 h r 16 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_17 (h r : ℝ) : ZPN209.xtt h r 11 (17 : Fin 24) = tab_xtt_row11 h r 17 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_18 (h r : ℝ) : ZPN209.xtt h r 11 (18 : Fin 24) = tab_xtt_row11 h r 18 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_19 (h r : ℝ) : ZPN209.xtt h r 11 (19 : Fin 24) = tab_xtt_row11 h r 19 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_20 (h r : ℝ) : ZPN209.xtt h r 11 (20 : Fin 24) = tab_xtt_row11 h r 20 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_21 (h r : ℝ) : ZPN209.xtt h r 11 (21 : Fin 24) = tab_xtt_row11 h r 21 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_22 (h r : ℝ) : ZPN209.xtt h r 11 (22 : Fin 24) = tab_xtt_row11 h r 22 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11_col_23 (h r : ℝ) : ZPN209.xtt h r 11 (23 : Fin 24) = tab_xtt_row11 h r 23 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.tt_row_2]
  norm_num [tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_11 (h r : ℝ) (j : Fin 24) : ZPN209.xtt h r 11 j = tab_xtt_row11 h r j := by
  fin_cases j
  · exact xtt_row_11_col_0 h r
  · exact xtt_row_11_col_1 h r
  · exact xtt_row_11_col_2 h r
  · exact xtt_row_11_col_3 h r
  · exact xtt_row_11_col_4 h r
  · exact xtt_row_11_col_5 h r
  · exact xtt_row_11_col_6 h r
  · exact xtt_row_11_col_7 h r
  · exact xtt_row_11_col_8 h r
  · exact xtt_row_11_col_9 h r
  · exact xtt_row_11_col_10 h r
  · exact xtt_row_11_col_11 h r
  · exact xtt_row_11_col_12 h r
  · exact xtt_row_11_col_13 h r
  · exact xtt_row_11_col_14 h r
  · exact xtt_row_11_col_15 h r
  · exact xtt_row_11_col_16 h r
  · exact xtt_row_11_col_17 h r
  · exact xtt_row_11_col_18 h r
  · exact xtt_row_11_col_19 h r
  · exact xtt_row_11_col_20 h r
  · exact xtt_row_11_col_21 h r
  · exact xtt_row_11_col_22 h r
  · exact xtt_row_11_col_23 h r

theorem jj_row_11_col_0 (h r : ℝ) : ZPN209.jj h r 11 (0 : Fin 24) = tab_jj_row11 h r 0 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_1 (h r : ℝ) : ZPN209.jj h r 11 (1 : Fin 24) = tab_jj_row11 h r 1 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_2 (h r : ℝ) : ZPN209.jj h r 11 (2 : Fin 24) = tab_jj_row11 h r 2 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_3 (h r : ℝ) : ZPN209.jj h r 11 (3 : Fin 24) = tab_jj_row11 h r 3 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_4 (h r : ℝ) : ZPN209.jj h r 11 (4 : Fin 24) = tab_jj_row11 h r 4 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_5 (h r : ℝ) : ZPN209.jj h r 11 (5 : Fin 24) = tab_jj_row11 h r 5 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_6 (h r : ℝ) : ZPN209.jj h r 11 (6 : Fin 24) = tab_jj_row11 h r 6 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_7 (h r : ℝ) : ZPN209.jj h r 11 (7 : Fin 24) = tab_jj_row11 h r 7 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_8 (h r : ℝ) : ZPN209.jj h r 11 (8 : Fin 24) = tab_jj_row11 h r 8 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_9 (h r : ℝ) : ZPN209.jj h r 11 (9 : Fin 24) = tab_jj_row11 h r 9 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_10 (h r : ℝ) : ZPN209.jj h r 11 (10 : Fin 24) = tab_jj_row11 h r 10 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_11 (h r : ℝ) : ZPN209.jj h r 11 (11 : Fin 24) = tab_jj_row11 h r 11 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_12 (h r : ℝ) : ZPN209.jj h r 11 (12 : Fin 24) = tab_jj_row11 h r 12 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_13 (h r : ℝ) : ZPN209.jj h r 11 (13 : Fin 24) = tab_jj_row11 h r 13 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_14 (h r : ℝ) : ZPN209.jj h r 11 (14 : Fin 24) = tab_jj_row11 h r 14 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_15 (h r : ℝ) : ZPN209.jj h r 11 (15 : Fin 24) = tab_jj_row11 h r 15 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_16 (h r : ℝ) : ZPN209.jj h r 11 (16 : Fin 24) = tab_jj_row11 h r 16 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_17 (h r : ℝ) : ZPN209.jj h r 11 (17 : Fin 24) = tab_jj_row11 h r 17 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_18 (h r : ℝ) : ZPN209.jj h r 11 (18 : Fin 24) = tab_jj_row11 h r 18 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_19 (h r : ℝ) : ZPN209.jj h r 11 (19 : Fin 24) = tab_jj_row11 h r 19 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_20 (h r : ℝ) : ZPN209.jj h r 11 (20 : Fin 24) = tab_jj_row11 h r 20 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_21 (h r : ℝ) : ZPN209.jj h r 11 (21 : Fin 24) = tab_jj_row11 h r 21 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_22 (h r : ℝ) : ZPN209.jj h r 11 (22 : Fin 24) = tab_jj_row11 h r 22 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11_col_23 (h r : ℝ) : ZPN209.jj h r 11 (23 : Fin 24) = tab_jj_row11 h r 23 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_11, ZPN209.yh_row_11, xyl_row_11, ZPN209.yl_row_11, ZPN209.bb_row_11, ZPN209.xb_row_11, ZPN209.tx_row_11, ZPN209.tt_row_11, xtx_row_11, xtt_row_11, ZPN209.xx_row_11]
  norm_num [tab_jj_row11, ZPN209.tab_xyh, ZPN209.tab_xyh_row11, ZPN209.tab_yh, ZPN209.tab_yh_row11, tab_xyl_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, ZPN209.tab_bb, ZPN209.tab_bb_row11, ZPN209.tab_xb, ZPN209.tab_xb_row11, ZPN209.tab_tx, ZPN209.tab_tx_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, tab_xtx_row11, tab_xtt_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_11 (h r : ℝ) (j : Fin 24) : ZPN209.jj h r 11 j = tab_jj_row11 h r j := by
  fin_cases j
  · exact jj_row_11_col_0 h r
  · exact jj_row_11_col_1 h r
  · exact jj_row_11_col_2 h r
  · exact jj_row_11_col_3 h r
  · exact jj_row_11_col_4 h r
  · exact jj_row_11_col_5 h r
  · exact jj_row_11_col_6 h r
  · exact jj_row_11_col_7 h r
  · exact jj_row_11_col_8 h r
  · exact jj_row_11_col_9 h r
  · exact jj_row_11_col_10 h r
  · exact jj_row_11_col_11 h r
  · exact jj_row_11_col_12 h r
  · exact jj_row_11_col_13 h r
  · exact jj_row_11_col_14 h r
  · exact jj_row_11_col_15 h r
  · exact jj_row_11_col_16 h r
  · exact jj_row_11_col_17 h r
  · exact jj_row_11_col_18 h r
  · exact jj_row_11_col_19 h r
  · exact jj_row_11_col_20 h r
  · exact jj_row_11_col_21 h r
  · exact jj_row_11_col_22 h r
  · exact jj_row_11_col_23 h r

theorem hsq_row_11_col_0 (h r : ℝ) : ZPN209.hsq h r 11 (0 : Fin 24) = tab_hsq_row11 h r 0 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_1 (h r : ℝ) : ZPN209.hsq h r 11 (1 : Fin 24) = tab_hsq_row11 h r 1 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_2 (h r : ℝ) : ZPN209.hsq h r 11 (2 : Fin 24) = tab_hsq_row11 h r 2 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_3 (h r : ℝ) : ZPN209.hsq h r 11 (3 : Fin 24) = tab_hsq_row11 h r 3 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_4 (h r : ℝ) : ZPN209.hsq h r 11 (4 : Fin 24) = tab_hsq_row11 h r 4 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_5 (h r : ℝ) : ZPN209.hsq h r 11 (5 : Fin 24) = tab_hsq_row11 h r 5 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_6 (h r : ℝ) : ZPN209.hsq h r 11 (6 : Fin 24) = tab_hsq_row11 h r 6 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_7 (h r : ℝ) : ZPN209.hsq h r 11 (7 : Fin 24) = tab_hsq_row11 h r 7 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_8 (h r : ℝ) : ZPN209.hsq h r 11 (8 : Fin 24) = tab_hsq_row11 h r 8 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_9 (h r : ℝ) : ZPN209.hsq h r 11 (9 : Fin 24) = tab_hsq_row11 h r 9 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_10 (h r : ℝ) : ZPN209.hsq h r 11 (10 : Fin 24) = tab_hsq_row11 h r 10 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_11 (h r : ℝ) : ZPN209.hsq h r 11 (11 : Fin 24) = tab_hsq_row11 h r 11 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_12 (h r : ℝ) : ZPN209.hsq h r 11 (12 : Fin 24) = tab_hsq_row11 h r 12 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_13 (h r : ℝ) : ZPN209.hsq h r 11 (13 : Fin 24) = tab_hsq_row11 h r 13 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_14 (h r : ℝ) : ZPN209.hsq h r 11 (14 : Fin 24) = tab_hsq_row11 h r 14 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_15 (h r : ℝ) : ZPN209.hsq h r 11 (15 : Fin 24) = tab_hsq_row11 h r 15 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_16 (h r : ℝ) : ZPN209.hsq h r 11 (16 : Fin 24) = tab_hsq_row11 h r 16 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_17 (h r : ℝ) : ZPN209.hsq h r 11 (17 : Fin 24) = tab_hsq_row11 h r 17 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_18 (h r : ℝ) : ZPN209.hsq h r 11 (18 : Fin 24) = tab_hsq_row11 h r 18 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_19 (h r : ℝ) : ZPN209.hsq h r 11 (19 : Fin 24) = tab_hsq_row11 h r 19 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_20 (h r : ℝ) : ZPN209.hsq h r 11 (20 : Fin 24) = tab_hsq_row11 h r 20 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_21 (h r : ℝ) : ZPN209.hsq h r 11 (21 : Fin 24) = tab_hsq_row11 h r 21 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_22 (h r : ℝ) : ZPN209.hsq h r 11 (22 : Fin 24) = tab_hsq_row11 h r 22 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11_col_23 (h r : ℝ) : ZPN209.hsq h r 11 (23 : Fin 24) = tab_hsq_row11 h r 23 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_11, ZPN209.hh_row_10, ZPN209.hh_row_20]
  norm_num [tab_hsq_row11, ZPN209.tab_hh, ZPN209.tab_hh_row11, ZPN209.tab_hh_row10, ZPN209.tab_hh_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_11 (h r : ℝ) (j : Fin 24) : ZPN209.hsq h r 11 j = tab_hsq_row11 h r j := by
  fin_cases j
  · exact hsq_row_11_col_0 h r
  · exact hsq_row_11_col_1 h r
  · exact hsq_row_11_col_2 h r
  · exact hsq_row_11_col_3 h r
  · exact hsq_row_11_col_4 h r
  · exact hsq_row_11_col_5 h r
  · exact hsq_row_11_col_6 h r
  · exact hsq_row_11_col_7 h r
  · exact hsq_row_11_col_8 h r
  · exact hsq_row_11_col_9 h r
  · exact hsq_row_11_col_10 h r
  · exact hsq_row_11_col_11 h r
  · exact hsq_row_11_col_12 h r
  · exact hsq_row_11_col_13 h r
  · exact hsq_row_11_col_14 h r
  · exact hsq_row_11_col_15 h r
  · exact hsq_row_11_col_16 h r
  · exact hsq_row_11_col_17 h r
  · exact hsq_row_11_col_18 h r
  · exact hsq_row_11_col_19 h r
  · exact hsq_row_11_col_20 h r
  · exact hsq_row_11_col_21 h r
  · exact hsq_row_11_col_22 h r
  · exact hsq_row_11_col_23 h r

theorem xbc_row_11_col_0 (h r : ℝ) : ZPN209.xbc h r 11 (0 : Fin 24) = tab_xbc_row11 h r 0 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_1 (h r : ℝ) : ZPN209.xbc h r 11 (1 : Fin 24) = tab_xbc_row11 h r 1 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_2 (h r : ℝ) : ZPN209.xbc h r 11 (2 : Fin 24) = tab_xbc_row11 h r 2 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_3 (h r : ℝ) : ZPN209.xbc h r 11 (3 : Fin 24) = tab_xbc_row11 h r 3 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_4 (h r : ℝ) : ZPN209.xbc h r 11 (4 : Fin 24) = tab_xbc_row11 h r 4 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_5 (h r : ℝ) : ZPN209.xbc h r 11 (5 : Fin 24) = tab_xbc_row11 h r 5 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_6 (h r : ℝ) : ZPN209.xbc h r 11 (6 : Fin 24) = tab_xbc_row11 h r 6 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_7 (h r : ℝ) : ZPN209.xbc h r 11 (7 : Fin 24) = tab_xbc_row11 h r 7 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_8 (h r : ℝ) : ZPN209.xbc h r 11 (8 : Fin 24) = tab_xbc_row11 h r 8 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_9 (h r : ℝ) : ZPN209.xbc h r 11 (9 : Fin 24) = tab_xbc_row11 h r 9 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_10 (h r : ℝ) : ZPN209.xbc h r 11 (10 : Fin 24) = tab_xbc_row11 h r 10 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_11 (h r : ℝ) : ZPN209.xbc h r 11 (11 : Fin 24) = tab_xbc_row11 h r 11 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_12 (h r : ℝ) : ZPN209.xbc h r 11 (12 : Fin 24) = tab_xbc_row11 h r 12 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_13 (h r : ℝ) : ZPN209.xbc h r 11 (13 : Fin 24) = tab_xbc_row11 h r 13 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_14 (h r : ℝ) : ZPN209.xbc h r 11 (14 : Fin 24) = tab_xbc_row11 h r 14 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_15 (h r : ℝ) : ZPN209.xbc h r 11 (15 : Fin 24) = tab_xbc_row11 h r 15 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_16 (h r : ℝ) : ZPN209.xbc h r 11 (16 : Fin 24) = tab_xbc_row11 h r 16 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_17 (h r : ℝ) : ZPN209.xbc h r 11 (17 : Fin 24) = tab_xbc_row11 h r 17 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_18 (h r : ℝ) : ZPN209.xbc h r 11 (18 : Fin 24) = tab_xbc_row11 h r 18 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_19 (h r : ℝ) : ZPN209.xbc h r 11 (19 : Fin 24) = tab_xbc_row11 h r 19 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_20 (h r : ℝ) : ZPN209.xbc h r 11 (20 : Fin 24) = tab_xbc_row11 h r 20 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_21 (h r : ℝ) : ZPN209.xbc h r 11 (21 : Fin 24) = tab_xbc_row11 h r 21 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_22 (h r : ℝ) : ZPN209.xbc h r 11 (22 : Fin 24) = tab_xbc_row11 h r 22 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11_col_23 (h r : ℝ) : ZPN209.xbc h r 11 (23 : Fin 24) = tab_xbc_row11 h r 23 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_11, ZPN209.bc_row_2]
  norm_num [tab_xbc_row11, ZPN209.tab_xx, ZPN209.tab_xx_row11, ZPN209.tab_bc, ZPN209.tab_bc_row2, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_11 (h r : ℝ) (j : Fin 24) : ZPN209.xbc h r 11 j = tab_xbc_row11 h r j := by
  fin_cases j
  · exact xbc_row_11_col_0 h r
  · exact xbc_row_11_col_1 h r
  · exact xbc_row_11_col_2 h r
  · exact xbc_row_11_col_3 h r
  · exact xbc_row_11_col_4 h r
  · exact xbc_row_11_col_5 h r
  · exact xbc_row_11_col_6 h r
  · exact xbc_row_11_col_7 h r
  · exact xbc_row_11_col_8 h r
  · exact xbc_row_11_col_9 h r
  · exact xbc_row_11_col_10 h r
  · exact xbc_row_11_col_11 h r
  · exact xbc_row_11_col_12 h r
  · exact xbc_row_11_col_13 h r
  · exact xbc_row_11_col_14 h r
  · exact xbc_row_11_col_15 h r
  · exact xbc_row_11_col_16 h r
  · exact xbc_row_11_col_17 h r
  · exact xbc_row_11_col_18 h r
  · exact xbc_row_11_col_19 h r
  · exact xbc_row_11_col_20 h r
  · exact xbc_row_11_col_21 h r
  · exact xbc_row_11_col_22 h r
  · exact xbc_row_11_col_23 h r

theorem ltx_row_5_col_0 (h r : ℝ) : ZPN209.ltx h r 5 (0 : Fin 24) = tab_ltx_row5 h r 0 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_1 (h r : ℝ) : ZPN209.ltx h r 5 (1 : Fin 24) = tab_ltx_row5 h r 1 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_2 (h r : ℝ) : ZPN209.ltx h r 5 (2 : Fin 24) = tab_ltx_row5 h r 2 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_3 (h r : ℝ) : ZPN209.ltx h r 5 (3 : Fin 24) = tab_ltx_row5 h r 3 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_4 (h r : ℝ) : ZPN209.ltx h r 5 (4 : Fin 24) = tab_ltx_row5 h r 4 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_5 (h r : ℝ) : ZPN209.ltx h r 5 (5 : Fin 24) = tab_ltx_row5 h r 5 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_6 (h r : ℝ) : ZPN209.ltx h r 5 (6 : Fin 24) = tab_ltx_row5 h r 6 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_7 (h r : ℝ) : ZPN209.ltx h r 5 (7 : Fin 24) = tab_ltx_row5 h r 7 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_8 (h r : ℝ) : ZPN209.ltx h r 5 (8 : Fin 24) = tab_ltx_row5 h r 8 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_9 (h r : ℝ) : ZPN209.ltx h r 5 (9 : Fin 24) = tab_ltx_row5 h r 9 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_10 (h r : ℝ) : ZPN209.ltx h r 5 (10 : Fin 24) = tab_ltx_row5 h r 10 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_11 (h r : ℝ) : ZPN209.ltx h r 5 (11 : Fin 24) = tab_ltx_row5 h r 11 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_12 (h r : ℝ) : ZPN209.ltx h r 5 (12 : Fin 24) = tab_ltx_row5 h r 12 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_13 (h r : ℝ) : ZPN209.ltx h r 5 (13 : Fin 24) = tab_ltx_row5 h r 13 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_14 (h r : ℝ) : ZPN209.ltx h r 5 (14 : Fin 24) = tab_ltx_row5 h r 14 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_15 (h r : ℝ) : ZPN209.ltx h r 5 (15 : Fin 24) = tab_ltx_row5 h r 15 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_16 (h r : ℝ) : ZPN209.ltx h r 5 (16 : Fin 24) = tab_ltx_row5 h r 16 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_17 (h r : ℝ) : ZPN209.ltx h r 5 (17 : Fin 24) = tab_ltx_row5 h r 17 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_18 (h r : ℝ) : ZPN209.ltx h r 5 (18 : Fin 24) = tab_ltx_row5 h r 18 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_19 (h r : ℝ) : ZPN209.ltx h r 5 (19 : Fin 24) = tab_ltx_row5 h r 19 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_20 (h r : ℝ) : ZPN209.ltx h r 5 (20 : Fin 24) = tab_ltx_row5 h r 20 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_21 (h r : ℝ) : ZPN209.ltx h r 5 (21 : Fin 24) = tab_ltx_row5 h r 21 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_22 (h r : ℝ) : ZPN209.ltx h r 5 (22 : Fin 24) = tab_ltx_row5 h r 22 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5_col_23 (h r : ℝ) : ZPN209.ltx h r 5 (23 : Fin 24) = tab_ltx_row5 h r 23 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.tx_row_4]
  norm_num [tab_ltx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_tx, ZPN209.tab_tx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_5 (h r : ℝ) (j : Fin 24) : ZPN209.ltx h r 5 j = tab_ltx_row5 h r j := by
  fin_cases j
  · exact ltx_row_5_col_0 h r
  · exact ltx_row_5_col_1 h r
  · exact ltx_row_5_col_2 h r
  · exact ltx_row_5_col_3 h r
  · exact ltx_row_5_col_4 h r
  · exact ltx_row_5_col_5 h r
  · exact ltx_row_5_col_6 h r
  · exact ltx_row_5_col_7 h r
  · exact ltx_row_5_col_8 h r
  · exact ltx_row_5_col_9 h r
  · exact ltx_row_5_col_10 h r
  · exact ltx_row_5_col_11 h r
  · exact ltx_row_5_col_12 h r
  · exact ltx_row_5_col_13 h r
  · exact ltx_row_5_col_14 h r
  · exact ltx_row_5_col_15 h r
  · exact ltx_row_5_col_16 h r
  · exact ltx_row_5_col_17 h r
  · exact ltx_row_5_col_18 h r
  · exact ltx_row_5_col_19 h r
  · exact ltx_row_5_col_20 h r
  · exact ltx_row_5_col_21 h r
  · exact ltx_row_5_col_22 h r
  · exact ltx_row_5_col_23 h r

theorem txl_row_5_col_0 (h r : ℝ) : ZPN209.txl h r 5 (0 : Fin 24) = tab_txl_row5 h r 0 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_1 (h r : ℝ) : ZPN209.txl h r 5 (1 : Fin 24) = tab_txl_row5 h r 1 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_2 (h r : ℝ) : ZPN209.txl h r 5 (2 : Fin 24) = tab_txl_row5 h r 2 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_3 (h r : ℝ) : ZPN209.txl h r 5 (3 : Fin 24) = tab_txl_row5 h r 3 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_4 (h r : ℝ) : ZPN209.txl h r 5 (4 : Fin 24) = tab_txl_row5 h r 4 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_5 (h r : ℝ) : ZPN209.txl h r 5 (5 : Fin 24) = tab_txl_row5 h r 5 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_6 (h r : ℝ) : ZPN209.txl h r 5 (6 : Fin 24) = tab_txl_row5 h r 6 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_7 (h r : ℝ) : ZPN209.txl h r 5 (7 : Fin 24) = tab_txl_row5 h r 7 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_8 (h r : ℝ) : ZPN209.txl h r 5 (8 : Fin 24) = tab_txl_row5 h r 8 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_9 (h r : ℝ) : ZPN209.txl h r 5 (9 : Fin 24) = tab_txl_row5 h r 9 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_10 (h r : ℝ) : ZPN209.txl h r 5 (10 : Fin 24) = tab_txl_row5 h r 10 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_11 (h r : ℝ) : ZPN209.txl h r 5 (11 : Fin 24) = tab_txl_row5 h r 11 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_12 (h r : ℝ) : ZPN209.txl h r 5 (12 : Fin 24) = tab_txl_row5 h r 12 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_13 (h r : ℝ) : ZPN209.txl h r 5 (13 : Fin 24) = tab_txl_row5 h r 13 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_14 (h r : ℝ) : ZPN209.txl h r 5 (14 : Fin 24) = tab_txl_row5 h r 14 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_15 (h r : ℝ) : ZPN209.txl h r 5 (15 : Fin 24) = tab_txl_row5 h r 15 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_16 (h r : ℝ) : ZPN209.txl h r 5 (16 : Fin 24) = tab_txl_row5 h r 16 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_17 (h r : ℝ) : ZPN209.txl h r 5 (17 : Fin 24) = tab_txl_row5 h r 17 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_18 (h r : ℝ) : ZPN209.txl h r 5 (18 : Fin 24) = tab_txl_row5 h r 18 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_19 (h r : ℝ) : ZPN209.txl h r 5 (19 : Fin 24) = tab_txl_row5 h r 19 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_20 (h r : ℝ) : ZPN209.txl h r 5 (20 : Fin 24) = tab_txl_row5 h r 20 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_21 (h r : ℝ) : ZPN209.txl h r 5 (21 : Fin 24) = tab_txl_row5 h r 21 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_22 (h r : ℝ) : ZPN209.txl h r 5 (22 : Fin 24) = tab_txl_row5 h r 22 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5_col_23 (h r : ℝ) : ZPN209.txl h r 5 (23 : Fin 24) = tab_txl_row5 h r 23 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_5, ZPN209.ll_row_6]
  norm_num [tab_txl_row5, ZPN209.tab_tx, ZPN209.tab_tx_row5, ZPN209.tab_ll, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_5 (h r : ℝ) (j : Fin 24) : ZPN209.txl h r 5 j = tab_txl_row5 h r j := by
  fin_cases j
  · exact txl_row_5_col_0 h r
  · exact txl_row_5_col_1 h r
  · exact txl_row_5_col_2 h r
  · exact txl_row_5_col_3 h r
  · exact txl_row_5_col_4 h r
  · exact txl_row_5_col_5 h r
  · exact txl_row_5_col_6 h r
  · exact txl_row_5_col_7 h r
  · exact txl_row_5_col_8 h r
  · exact txl_row_5_col_9 h r
  · exact txl_row_5_col_10 h r
  · exact txl_row_5_col_11 h r
  · exact txl_row_5_col_12 h r
  · exact txl_row_5_col_13 h r
  · exact txl_row_5_col_14 h r
  · exact txl_row_5_col_15 h r
  · exact txl_row_5_col_16 h r
  · exact txl_row_5_col_17 h r
  · exact txl_row_5_col_18 h r
  · exact txl_row_5_col_19 h r
  · exact txl_row_5_col_20 h r
  · exact txl_row_5_col_21 h r
  · exact txl_row_5_col_22 h r
  · exact txl_row_5_col_23 h r

theorem comtx_row_5_col_0 (h r : ℝ) : ZPN209.comtx h r 5 (0 : Fin 24) = tab_comtx_row5 h r 0 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_1 (h r : ℝ) : ZPN209.comtx h r 5 (1 : Fin 24) = tab_comtx_row5 h r 1 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_2 (h r : ℝ) : ZPN209.comtx h r 5 (2 : Fin 24) = tab_comtx_row5 h r 2 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_3 (h r : ℝ) : ZPN209.comtx h r 5 (3 : Fin 24) = tab_comtx_row5 h r 3 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_4 (h r : ℝ) : ZPN209.comtx h r 5 (4 : Fin 24) = tab_comtx_row5 h r 4 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_5 (h r : ℝ) : ZPN209.comtx h r 5 (5 : Fin 24) = tab_comtx_row5 h r 5 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_6 (h r : ℝ) : ZPN209.comtx h r 5 (6 : Fin 24) = tab_comtx_row5 h r 6 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_7 (h r : ℝ) : ZPN209.comtx h r 5 (7 : Fin 24) = tab_comtx_row5 h r 7 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_8 (h r : ℝ) : ZPN209.comtx h r 5 (8 : Fin 24) = tab_comtx_row5 h r 8 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_9 (h r : ℝ) : ZPN209.comtx h r 5 (9 : Fin 24) = tab_comtx_row5 h r 9 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_10 (h r : ℝ) : ZPN209.comtx h r 5 (10 : Fin 24) = tab_comtx_row5 h r 10 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_11 (h r : ℝ) : ZPN209.comtx h r 5 (11 : Fin 24) = tab_comtx_row5 h r 11 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_12 (h r : ℝ) : ZPN209.comtx h r 5 (12 : Fin 24) = tab_comtx_row5 h r 12 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_13 (h r : ℝ) : ZPN209.comtx h r 5 (13 : Fin 24) = tab_comtx_row5 h r 13 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_14 (h r : ℝ) : ZPN209.comtx h r 5 (14 : Fin 24) = tab_comtx_row5 h r 14 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_15 (h r : ℝ) : ZPN209.comtx h r 5 (15 : Fin 24) = tab_comtx_row5 h r 15 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_16 (h r : ℝ) : ZPN209.comtx h r 5 (16 : Fin 24) = tab_comtx_row5 h r 16 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_17 (h r : ℝ) : ZPN209.comtx h r 5 (17 : Fin 24) = tab_comtx_row5 h r 17 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_18 (h r : ℝ) : ZPN209.comtx h r 5 (18 : Fin 24) = tab_comtx_row5 h r 18 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_19 (h r : ℝ) : ZPN209.comtx h r 5 (19 : Fin 24) = tab_comtx_row5 h r 19 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_20 (h r : ℝ) : ZPN209.comtx h r 5 (20 : Fin 24) = tab_comtx_row5 h r 20 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_21 (h r : ℝ) : ZPN209.comtx h r 5 (21 : Fin 24) = tab_comtx_row5 h r 21 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_22 (h r : ℝ) : ZPN209.comtx h r 5 (22 : Fin 24) = tab_comtx_row5 h r 22 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5_col_23 (h r : ℝ) : ZPN209.comtx h r 5 (23 : Fin 24) = tab_comtx_row5 h r 23 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_5, txl_row_5]
  norm_num [tab_comtx_row5, tab_ltx_row5, tab_txl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_5 (h r : ℝ) (j : Fin 24) : ZPN209.comtx h r 5 j = tab_comtx_row5 h r j := by
  fin_cases j
  · exact comtx_row_5_col_0 h r
  · exact comtx_row_5_col_1 h r
  · exact comtx_row_5_col_2 h r
  · exact comtx_row_5_col_3 h r
  · exact comtx_row_5_col_4 h r
  · exact comtx_row_5_col_5 h r
  · exact comtx_row_5_col_6 h r
  · exact comtx_row_5_col_7 h r
  · exact comtx_row_5_col_8 h r
  · exact comtx_row_5_col_9 h r
  · exact comtx_row_5_col_10 h r
  · exact comtx_row_5_col_11 h r
  · exact comtx_row_5_col_12 h r
  · exact comtx_row_5_col_13 h r
  · exact comtx_row_5_col_14 h r
  · exact comtx_row_5_col_15 h r
  · exact comtx_row_5_col_16 h r
  · exact comtx_row_5_col_17 h r
  · exact comtx_row_5_col_18 h r
  · exact comtx_row_5_col_19 h r
  · exact comtx_row_5_col_20 h r
  · exact comtx_row_5_col_21 h r
  · exact comtx_row_5_col_22 h r
  · exact comtx_row_5_col_23 h r

theorem yctx_row_11_col_0 (h r : ℝ) : ZPN209.yctx h r 11 (0 : Fin 24) = tab_yctx_row11 h r 0 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_1 (h r : ℝ) : ZPN209.yctx h r 11 (1 : Fin 24) = tab_yctx_row11 h r 1 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_2 (h r : ℝ) : ZPN209.yctx h r 11 (2 : Fin 24) = tab_yctx_row11 h r 2 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_3 (h r : ℝ) : ZPN209.yctx h r 11 (3 : Fin 24) = tab_yctx_row11 h r 3 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_4 (h r : ℝ) : ZPN209.yctx h r 11 (4 : Fin 24) = tab_yctx_row11 h r 4 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_5 (h r : ℝ) : ZPN209.yctx h r 11 (5 : Fin 24) = tab_yctx_row11 h r 5 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_6 (h r : ℝ) : ZPN209.yctx h r 11 (6 : Fin 24) = tab_yctx_row11 h r 6 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_7 (h r : ℝ) : ZPN209.yctx h r 11 (7 : Fin 24) = tab_yctx_row11 h r 7 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_8 (h r : ℝ) : ZPN209.yctx h r 11 (8 : Fin 24) = tab_yctx_row11 h r 8 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_9 (h r : ℝ) : ZPN209.yctx h r 11 (9 : Fin 24) = tab_yctx_row11 h r 9 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_10 (h r : ℝ) : ZPN209.yctx h r 11 (10 : Fin 24) = tab_yctx_row11 h r 10 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_11 (h r : ℝ) : ZPN209.yctx h r 11 (11 : Fin 24) = tab_yctx_row11 h r 11 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_12 (h r : ℝ) : ZPN209.yctx h r 11 (12 : Fin 24) = tab_yctx_row11 h r 12 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_13 (h r : ℝ) : ZPN209.yctx h r 11 (13 : Fin 24) = tab_yctx_row11 h r 13 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_14 (h r : ℝ) : ZPN209.yctx h r 11 (14 : Fin 24) = tab_yctx_row11 h r 14 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_15 (h r : ℝ) : ZPN209.yctx h r 11 (15 : Fin 24) = tab_yctx_row11 h r 15 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_16 (h r : ℝ) : ZPN209.yctx h r 11 (16 : Fin 24) = tab_yctx_row11 h r 16 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_17 (h r : ℝ) : ZPN209.yctx h r 11 (17 : Fin 24) = tab_yctx_row11 h r 17 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_18 (h r : ℝ) : ZPN209.yctx h r 11 (18 : Fin 24) = tab_yctx_row11 h r 18 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_19 (h r : ℝ) : ZPN209.yctx h r 11 (19 : Fin 24) = tab_yctx_row11 h r 19 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_20 (h r : ℝ) : ZPN209.yctx h r 11 (20 : Fin 24) = tab_yctx_row11 h r 20 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_21 (h r : ℝ) : ZPN209.yctx h r 11 (21 : Fin 24) = tab_yctx_row11 h r 21 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_22 (h r : ℝ) : ZPN209.yctx h r 11 (22 : Fin 24) = tab_yctx_row11 h r 22 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11_col_23 (h r : ℝ) : ZPN209.yctx h r 11 (23 : Fin 24) = tab_yctx_row11 h r 23 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, comtx_row_5]
  norm_num [tab_yctx_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_comtx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_11 (h r : ℝ) (j : Fin 24) : ZPN209.yctx h r 11 j = tab_yctx_row11 h r j := by
  fin_cases j
  · exact yctx_row_11_col_0 h r
  · exact yctx_row_11_col_1 h r
  · exact yctx_row_11_col_2 h r
  · exact yctx_row_11_col_3 h r
  · exact yctx_row_11_col_4 h r
  · exact yctx_row_11_col_5 h r
  · exact yctx_row_11_col_6 h r
  · exact yctx_row_11_col_7 h r
  · exact yctx_row_11_col_8 h r
  · exact yctx_row_11_col_9 h r
  · exact yctx_row_11_col_10 h r
  · exact yctx_row_11_col_11 h r
  · exact yctx_row_11_col_12 h r
  · exact yctx_row_11_col_13 h r
  · exact yctx_row_11_col_14 h r
  · exact yctx_row_11_col_15 h r
  · exact yctx_row_11_col_16 h r
  · exact yctx_row_11_col_17 h r
  · exact yctx_row_11_col_18 h r
  · exact yctx_row_11_col_19 h r
  · exact yctx_row_11_col_20 h r
  · exact yctx_row_11_col_21 h r
  · exact yctx_row_11_col_22 h r
  · exact yctx_row_11_col_23 h r

theorem lbc_row_5_col_0 (h r : ℝ) : ZPN209.lbc h r 5 (0 : Fin 24) = tab_lbc_row5 h r 0 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_1 (h r : ℝ) : ZPN209.lbc h r 5 (1 : Fin 24) = tab_lbc_row5 h r 1 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_2 (h r : ℝ) : ZPN209.lbc h r 5 (2 : Fin 24) = tab_lbc_row5 h r 2 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_3 (h r : ℝ) : ZPN209.lbc h r 5 (3 : Fin 24) = tab_lbc_row5 h r 3 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_4 (h r : ℝ) : ZPN209.lbc h r 5 (4 : Fin 24) = tab_lbc_row5 h r 4 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_5 (h r : ℝ) : ZPN209.lbc h r 5 (5 : Fin 24) = tab_lbc_row5 h r 5 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_6 (h r : ℝ) : ZPN209.lbc h r 5 (6 : Fin 24) = tab_lbc_row5 h r 6 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_7 (h r : ℝ) : ZPN209.lbc h r 5 (7 : Fin 24) = tab_lbc_row5 h r 7 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_8 (h r : ℝ) : ZPN209.lbc h r 5 (8 : Fin 24) = tab_lbc_row5 h r 8 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_9 (h r : ℝ) : ZPN209.lbc h r 5 (9 : Fin 24) = tab_lbc_row5 h r 9 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_10 (h r : ℝ) : ZPN209.lbc h r 5 (10 : Fin 24) = tab_lbc_row5 h r 10 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_11 (h r : ℝ) : ZPN209.lbc h r 5 (11 : Fin 24) = tab_lbc_row5 h r 11 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_12 (h r : ℝ) : ZPN209.lbc h r 5 (12 : Fin 24) = tab_lbc_row5 h r 12 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_13 (h r : ℝ) : ZPN209.lbc h r 5 (13 : Fin 24) = tab_lbc_row5 h r 13 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_14 (h r : ℝ) : ZPN209.lbc h r 5 (14 : Fin 24) = tab_lbc_row5 h r 14 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_15 (h r : ℝ) : ZPN209.lbc h r 5 (15 : Fin 24) = tab_lbc_row5 h r 15 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_16 (h r : ℝ) : ZPN209.lbc h r 5 (16 : Fin 24) = tab_lbc_row5 h r 16 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_17 (h r : ℝ) : ZPN209.lbc h r 5 (17 : Fin 24) = tab_lbc_row5 h r 17 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_18 (h r : ℝ) : ZPN209.lbc h r 5 (18 : Fin 24) = tab_lbc_row5 h r 18 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_19 (h r : ℝ) : ZPN209.lbc h r 5 (19 : Fin 24) = tab_lbc_row5 h r 19 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_20 (h r : ℝ) : ZPN209.lbc h r 5 (20 : Fin 24) = tab_lbc_row5 h r 20 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_21 (h r : ℝ) : ZPN209.lbc h r 5 (21 : Fin 24) = tab_lbc_row5 h r 21 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_22 (h r : ℝ) : ZPN209.lbc h r 5 (22 : Fin 24) = tab_lbc_row5 h r 22 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5_col_23 (h r : ℝ) : ZPN209.lbc h r 5 (23 : Fin 24) = tab_lbc_row5 h r 23 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_5, ZPN209.bc_row_4]
  norm_num [tab_lbc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row5, ZPN209.tab_bc, ZPN209.tab_bc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_5 (h r : ℝ) (j : Fin 24) : ZPN209.lbc h r 5 j = tab_lbc_row5 h r j := by
  fin_cases j
  · exact lbc_row_5_col_0 h r
  · exact lbc_row_5_col_1 h r
  · exact lbc_row_5_col_2 h r
  · exact lbc_row_5_col_3 h r
  · exact lbc_row_5_col_4 h r
  · exact lbc_row_5_col_5 h r
  · exact lbc_row_5_col_6 h r
  · exact lbc_row_5_col_7 h r
  · exact lbc_row_5_col_8 h r
  · exact lbc_row_5_col_9 h r
  · exact lbc_row_5_col_10 h r
  · exact lbc_row_5_col_11 h r
  · exact lbc_row_5_col_12 h r
  · exact lbc_row_5_col_13 h r
  · exact lbc_row_5_col_14 h r
  · exact lbc_row_5_col_15 h r
  · exact lbc_row_5_col_16 h r
  · exact lbc_row_5_col_17 h r
  · exact lbc_row_5_col_18 h r
  · exact lbc_row_5_col_19 h r
  · exact lbc_row_5_col_20 h r
  · exact lbc_row_5_col_21 h r
  · exact lbc_row_5_col_22 h r
  · exact lbc_row_5_col_23 h r

theorem bcl_row_5_col_0 (h r : ℝ) : ZPN209.bcl h r 5 (0 : Fin 24) = tab_bcl_row5 h r 0 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_1 (h r : ℝ) : ZPN209.bcl h r 5 (1 : Fin 24) = tab_bcl_row5 h r 1 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_2 (h r : ℝ) : ZPN209.bcl h r 5 (2 : Fin 24) = tab_bcl_row5 h r 2 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_3 (h r : ℝ) : ZPN209.bcl h r 5 (3 : Fin 24) = tab_bcl_row5 h r 3 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_4 (h r : ℝ) : ZPN209.bcl h r 5 (4 : Fin 24) = tab_bcl_row5 h r 4 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_5 (h r : ℝ) : ZPN209.bcl h r 5 (5 : Fin 24) = tab_bcl_row5 h r 5 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_6 (h r : ℝ) : ZPN209.bcl h r 5 (6 : Fin 24) = tab_bcl_row5 h r 6 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_7 (h r : ℝ) : ZPN209.bcl h r 5 (7 : Fin 24) = tab_bcl_row5 h r 7 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_8 (h r : ℝ) : ZPN209.bcl h r 5 (8 : Fin 24) = tab_bcl_row5 h r 8 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_9 (h r : ℝ) : ZPN209.bcl h r 5 (9 : Fin 24) = tab_bcl_row5 h r 9 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_10 (h r : ℝ) : ZPN209.bcl h r 5 (10 : Fin 24) = tab_bcl_row5 h r 10 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_11 (h r : ℝ) : ZPN209.bcl h r 5 (11 : Fin 24) = tab_bcl_row5 h r 11 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_12 (h r : ℝ) : ZPN209.bcl h r 5 (12 : Fin 24) = tab_bcl_row5 h r 12 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_13 (h r : ℝ) : ZPN209.bcl h r 5 (13 : Fin 24) = tab_bcl_row5 h r 13 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_14 (h r : ℝ) : ZPN209.bcl h r 5 (14 : Fin 24) = tab_bcl_row5 h r 14 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_15 (h r : ℝ) : ZPN209.bcl h r 5 (15 : Fin 24) = tab_bcl_row5 h r 15 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_16 (h r : ℝ) : ZPN209.bcl h r 5 (16 : Fin 24) = tab_bcl_row5 h r 16 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_17 (h r : ℝ) : ZPN209.bcl h r 5 (17 : Fin 24) = tab_bcl_row5 h r 17 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_18 (h r : ℝ) : ZPN209.bcl h r 5 (18 : Fin 24) = tab_bcl_row5 h r 18 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_19 (h r : ℝ) : ZPN209.bcl h r 5 (19 : Fin 24) = tab_bcl_row5 h r 19 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_20 (h r : ℝ) : ZPN209.bcl h r 5 (20 : Fin 24) = tab_bcl_row5 h r 20 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_21 (h r : ℝ) : ZPN209.bcl h r 5 (21 : Fin 24) = tab_bcl_row5 h r 21 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_22 (h r : ℝ) : ZPN209.bcl h r 5 (22 : Fin 24) = tab_bcl_row5 h r 22 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5_col_23 (h r : ℝ) : ZPN209.bcl h r 5 (23 : Fin 24) = tab_bcl_row5 h r 23 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_5, ZPN209.ll_row_1, ZPN209.ll_row_6]
  norm_num [tab_bcl_row5, ZPN209.tab_bc, ZPN209.tab_bc_row5, ZPN209.tab_ll, ZPN209.tab_ll_row1, ZPN209.tab_ll_row6, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_5 (h r : ℝ) (j : Fin 24) : ZPN209.bcl h r 5 j = tab_bcl_row5 h r j := by
  fin_cases j
  · exact bcl_row_5_col_0 h r
  · exact bcl_row_5_col_1 h r
  · exact bcl_row_5_col_2 h r
  · exact bcl_row_5_col_3 h r
  · exact bcl_row_5_col_4 h r
  · exact bcl_row_5_col_5 h r
  · exact bcl_row_5_col_6 h r
  · exact bcl_row_5_col_7 h r
  · exact bcl_row_5_col_8 h r
  · exact bcl_row_5_col_9 h r
  · exact bcl_row_5_col_10 h r
  · exact bcl_row_5_col_11 h r
  · exact bcl_row_5_col_12 h r
  · exact bcl_row_5_col_13 h r
  · exact bcl_row_5_col_14 h r
  · exact bcl_row_5_col_15 h r
  · exact bcl_row_5_col_16 h r
  · exact bcl_row_5_col_17 h r
  · exact bcl_row_5_col_18 h r
  · exact bcl_row_5_col_19 h r
  · exact bcl_row_5_col_20 h r
  · exact bcl_row_5_col_21 h r
  · exact bcl_row_5_col_22 h r
  · exact bcl_row_5_col_23 h r

theorem combc_row_5_col_0 (h r : ℝ) : ZPN209.combc h r 5 (0 : Fin 24) = tab_combc_row5 h r 0 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_1 (h r : ℝ) : ZPN209.combc h r 5 (1 : Fin 24) = tab_combc_row5 h r 1 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_2 (h r : ℝ) : ZPN209.combc h r 5 (2 : Fin 24) = tab_combc_row5 h r 2 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_3 (h r : ℝ) : ZPN209.combc h r 5 (3 : Fin 24) = tab_combc_row5 h r 3 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_4 (h r : ℝ) : ZPN209.combc h r 5 (4 : Fin 24) = tab_combc_row5 h r 4 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_5 (h r : ℝ) : ZPN209.combc h r 5 (5 : Fin 24) = tab_combc_row5 h r 5 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_6 (h r : ℝ) : ZPN209.combc h r 5 (6 : Fin 24) = tab_combc_row5 h r 6 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_7 (h r : ℝ) : ZPN209.combc h r 5 (7 : Fin 24) = tab_combc_row5 h r 7 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_8 (h r : ℝ) : ZPN209.combc h r 5 (8 : Fin 24) = tab_combc_row5 h r 8 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_9 (h r : ℝ) : ZPN209.combc h r 5 (9 : Fin 24) = tab_combc_row5 h r 9 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_10 (h r : ℝ) : ZPN209.combc h r 5 (10 : Fin 24) = tab_combc_row5 h r 10 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_11 (h r : ℝ) : ZPN209.combc h r 5 (11 : Fin 24) = tab_combc_row5 h r 11 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_12 (h r : ℝ) : ZPN209.combc h r 5 (12 : Fin 24) = tab_combc_row5 h r 12 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_13 (h r : ℝ) : ZPN209.combc h r 5 (13 : Fin 24) = tab_combc_row5 h r 13 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_14 (h r : ℝ) : ZPN209.combc h r 5 (14 : Fin 24) = tab_combc_row5 h r 14 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_15 (h r : ℝ) : ZPN209.combc h r 5 (15 : Fin 24) = tab_combc_row5 h r 15 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_16 (h r : ℝ) : ZPN209.combc h r 5 (16 : Fin 24) = tab_combc_row5 h r 16 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_17 (h r : ℝ) : ZPN209.combc h r 5 (17 : Fin 24) = tab_combc_row5 h r 17 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_18 (h r : ℝ) : ZPN209.combc h r 5 (18 : Fin 24) = tab_combc_row5 h r 18 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_19 (h r : ℝ) : ZPN209.combc h r 5 (19 : Fin 24) = tab_combc_row5 h r 19 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_20 (h r : ℝ) : ZPN209.combc h r 5 (20 : Fin 24) = tab_combc_row5 h r 20 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_21 (h r : ℝ) : ZPN209.combc h r 5 (21 : Fin 24) = tab_combc_row5 h r 21 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_22 (h r : ℝ) : ZPN209.combc h r 5 (22 : Fin 24) = tab_combc_row5 h r 22 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5_col_23 (h r : ℝ) : ZPN209.combc h r 5 (23 : Fin 24) = tab_combc_row5 h r 23 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_5, bcl_row_5]
  norm_num [tab_combc_row5, tab_lbc_row5, tab_bcl_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_5 (h r : ℝ) (j : Fin 24) : ZPN209.combc h r 5 j = tab_combc_row5 h r j := by
  fin_cases j
  · exact combc_row_5_col_0 h r
  · exact combc_row_5_col_1 h r
  · exact combc_row_5_col_2 h r
  · exact combc_row_5_col_3 h r
  · exact combc_row_5_col_4 h r
  · exact combc_row_5_col_5 h r
  · exact combc_row_5_col_6 h r
  · exact combc_row_5_col_7 h r
  · exact combc_row_5_col_8 h r
  · exact combc_row_5_col_9 h r
  · exact combc_row_5_col_10 h r
  · exact combc_row_5_col_11 h r
  · exact combc_row_5_col_12 h r
  · exact combc_row_5_col_13 h r
  · exact combc_row_5_col_14 h r
  · exact combc_row_5_col_15 h r
  · exact combc_row_5_col_16 h r
  · exact combc_row_5_col_17 h r
  · exact combc_row_5_col_18 h r
  · exact combc_row_5_col_19 h r
  · exact combc_row_5_col_20 h r
  · exact combc_row_5_col_21 h r
  · exact combc_row_5_col_22 h r
  · exact combc_row_5_col_23 h r

theorem ycbc_row_11_col_0 (h r : ℝ) : ZPN209.ycbc h r 11 (0 : Fin 24) = tab_ycbc_row11 h r 0 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_1 (h r : ℝ) : ZPN209.ycbc h r 11 (1 : Fin 24) = tab_ycbc_row11 h r 1 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_2 (h r : ℝ) : ZPN209.ycbc h r 11 (2 : Fin 24) = tab_ycbc_row11 h r 2 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_3 (h r : ℝ) : ZPN209.ycbc h r 11 (3 : Fin 24) = tab_ycbc_row11 h r 3 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_4 (h r : ℝ) : ZPN209.ycbc h r 11 (4 : Fin 24) = tab_ycbc_row11 h r 4 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_5 (h r : ℝ) : ZPN209.ycbc h r 11 (5 : Fin 24) = tab_ycbc_row11 h r 5 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_6 (h r : ℝ) : ZPN209.ycbc h r 11 (6 : Fin 24) = tab_ycbc_row11 h r 6 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_7 (h r : ℝ) : ZPN209.ycbc h r 11 (7 : Fin 24) = tab_ycbc_row11 h r 7 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_8 (h r : ℝ) : ZPN209.ycbc h r 11 (8 : Fin 24) = tab_ycbc_row11 h r 8 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_9 (h r : ℝ) : ZPN209.ycbc h r 11 (9 : Fin 24) = tab_ycbc_row11 h r 9 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_10 (h r : ℝ) : ZPN209.ycbc h r 11 (10 : Fin 24) = tab_ycbc_row11 h r 10 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_11 (h r : ℝ) : ZPN209.ycbc h r 11 (11 : Fin 24) = tab_ycbc_row11 h r 11 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_12 (h r : ℝ) : ZPN209.ycbc h r 11 (12 : Fin 24) = tab_ycbc_row11 h r 12 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_13 (h r : ℝ) : ZPN209.ycbc h r 11 (13 : Fin 24) = tab_ycbc_row11 h r 13 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_14 (h r : ℝ) : ZPN209.ycbc h r 11 (14 : Fin 24) = tab_ycbc_row11 h r 14 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_15 (h r : ℝ) : ZPN209.ycbc h r 11 (15 : Fin 24) = tab_ycbc_row11 h r 15 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_16 (h r : ℝ) : ZPN209.ycbc h r 11 (16 : Fin 24) = tab_ycbc_row11 h r 16 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_17 (h r : ℝ) : ZPN209.ycbc h r 11 (17 : Fin 24) = tab_ycbc_row11 h r 17 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_18 (h r : ℝ) : ZPN209.ycbc h r 11 (18 : Fin 24) = tab_ycbc_row11 h r 18 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_19 (h r : ℝ) : ZPN209.ycbc h r 11 (19 : Fin 24) = tab_ycbc_row11 h r 19 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_20 (h r : ℝ) : ZPN209.ycbc h r 11 (20 : Fin 24) = tab_ycbc_row11 h r 20 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_21 (h r : ℝ) : ZPN209.ycbc h r 11 (21 : Fin 24) = tab_ycbc_row11 h r 21 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_22 (h r : ℝ) : ZPN209.ycbc h r 11 (22 : Fin 24) = tab_ycbc_row11 h r 22 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11_col_23 (h r : ℝ) : ZPN209.ycbc h r 11 (23 : Fin 24) = tab_ycbc_row11 h r 23 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_11, combc_row_5]
  norm_num [tab_ycbc_row11, ZPN209.tab_yy, ZPN209.tab_yy_row11, tab_combc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_11 (h r : ℝ) (j : Fin 24) : ZPN209.ycbc h r 11 j = tab_ycbc_row11 h r j := by
  fin_cases j
  · exact ycbc_row_11_col_0 h r
  · exact ycbc_row_11_col_1 h r
  · exact ycbc_row_11_col_2 h r
  · exact ycbc_row_11_col_3 h r
  · exact ycbc_row_11_col_4 h r
  · exact ycbc_row_11_col_5 h r
  · exact ycbc_row_11_col_6 h r
  · exact ycbc_row_11_col_7 h r
  · exact ycbc_row_11_col_8 h r
  · exact ycbc_row_11_col_9 h r
  · exact ycbc_row_11_col_10 h r
  · exact ycbc_row_11_col_11 h r
  · exact ycbc_row_11_col_12 h r
  · exact ycbc_row_11_col_13 h r
  · exact ycbc_row_11_col_14 h r
  · exact ycbc_row_11_col_15 h r
  · exact ycbc_row_11_col_16 h r
  · exact ycbc_row_11_col_17 h r
  · exact ycbc_row_11_col_18 h r
  · exact ycbc_row_11_col_19 h r
  · exact ycbc_row_11_col_20 h r
  · exact ycbc_row_11_col_21 h r
  · exact ycbc_row_11_col_22 h r
  · exact ycbc_row_11_col_23 h r

theorem bc_row_12_col_0 (h r : ℝ) : ZPN209.bc h r 12 (0 : Fin 24) = tab_bc_row12 h r 0 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_1 (h r : ℝ) : ZPN209.bc h r 12 (1 : Fin 24) = tab_bc_row12 h r 1 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_2 (h r : ℝ) : ZPN209.bc h r 12 (2 : Fin 24) = tab_bc_row12 h r 2 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_3 (h r : ℝ) : ZPN209.bc h r 12 (3 : Fin 24) = tab_bc_row12 h r 3 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_4 (h r : ℝ) : ZPN209.bc h r 12 (4 : Fin 24) = tab_bc_row12 h r 4 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_5 (h r : ℝ) : ZPN209.bc h r 12 (5 : Fin 24) = tab_bc_row12 h r 5 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_6 (h r : ℝ) : ZPN209.bc h r 12 (6 : Fin 24) = tab_bc_row12 h r 6 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_7 (h r : ℝ) : ZPN209.bc h r 12 (7 : Fin 24) = tab_bc_row12 h r 7 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_8 (h r : ℝ) : ZPN209.bc h r 12 (8 : Fin 24) = tab_bc_row12 h r 8 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_9 (h r : ℝ) : ZPN209.bc h r 12 (9 : Fin 24) = tab_bc_row12 h r 9 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_10 (h r : ℝ) : ZPN209.bc h r 12 (10 : Fin 24) = tab_bc_row12 h r 10 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_11 (h r : ℝ) : ZPN209.bc h r 12 (11 : Fin 24) = tab_bc_row12 h r 11 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_12 (h r : ℝ) : ZPN209.bc h r 12 (12 : Fin 24) = tab_bc_row12 h r 12 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_13 (h r : ℝ) : ZPN209.bc h r 12 (13 : Fin 24) = tab_bc_row12 h r 13 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_14 (h r : ℝ) : ZPN209.bc h r 12 (14 : Fin 24) = tab_bc_row12 h r 14 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_15 (h r : ℝ) : ZPN209.bc h r 12 (15 : Fin 24) = tab_bc_row12 h r 15 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_16 (h r : ℝ) : ZPN209.bc h r 12 (16 : Fin 24) = tab_bc_row12 h r 16 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_17 (h r : ℝ) : ZPN209.bc h r 12 (17 : Fin 24) = tab_bc_row12 h r 17 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_18 (h r : ℝ) : ZPN209.bc h r 12 (18 : Fin 24) = tab_bc_row12 h r 18 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_19 (h r : ℝ) : ZPN209.bc h r 12 (19 : Fin 24) = tab_bc_row12 h r 19 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_20 (h r : ℝ) : ZPN209.bc h r 12 (20 : Fin 24) = tab_bc_row12 h r 20 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_21 (h r : ℝ) : ZPN209.bc h r 12 (21 : Fin 24) = tab_bc_row12 h r 21 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_22 (h r : ℝ) : ZPN209.bc h r 12 (22 : Fin 24) = tab_bc_row12 h r 22 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12_col_23 (h r : ℝ) : ZPN209.bc h r 12 (23 : Fin 24) = tab_bc_row12 h r 23 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_12, ZPN209.tt_row_12]
  norm_num [tab_bc_row12, ZPN209.tab_tx, ZPN209.tab_tx_row12, ZPN209.tab_tt, ZPN209.tab_tt_row12, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_12 (h r : ℝ) (j : Fin 24) : ZPN209.bc h r 12 j = tab_bc_row12 h r j := by
  fin_cases j
  · exact bc_row_12_col_0 h r
  · exact bc_row_12_col_1 h r
  · exact bc_row_12_col_2 h r
  · exact bc_row_12_col_3 h r
  · exact bc_row_12_col_4 h r
  · exact bc_row_12_col_5 h r
  · exact bc_row_12_col_6 h r
  · exact bc_row_12_col_7 h r
  · exact bc_row_12_col_8 h r
  · exact bc_row_12_col_9 h r
  · exact bc_row_12_col_10 h r
  · exact bc_row_12_col_11 h r
  · exact bc_row_12_col_12 h r
  · exact bc_row_12_col_13 h r
  · exact bc_row_12_col_14 h r
  · exact bc_row_12_col_15 h r
  · exact bc_row_12_col_16 h r
  · exact bc_row_12_col_17 h r
  · exact bc_row_12_col_18 h r
  · exact bc_row_12_col_19 h r
  · exact bc_row_12_col_20 h r
  · exact bc_row_12_col_21 h r
  · exact bc_row_12_col_22 h r
  · exact bc_row_12_col_23 h r

theorem bcsq_row_11_col_0 (h r : ℝ) : ZPN209.bcsq h r 11 (0 : Fin 24) = tab_bcsq_row11 h r 0 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_1 (h r : ℝ) : ZPN209.bcsq h r 11 (1 : Fin 24) = tab_bcsq_row11 h r 1 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_2 (h r : ℝ) : ZPN209.bcsq h r 11 (2 : Fin 24) = tab_bcsq_row11 h r 2 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_3 (h r : ℝ) : ZPN209.bcsq h r 11 (3 : Fin 24) = tab_bcsq_row11 h r 3 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_4 (h r : ℝ) : ZPN209.bcsq h r 11 (4 : Fin 24) = tab_bcsq_row11 h r 4 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_5 (h r : ℝ) : ZPN209.bcsq h r 11 (5 : Fin 24) = tab_bcsq_row11 h r 5 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_6 (h r : ℝ) : ZPN209.bcsq h r 11 (6 : Fin 24) = tab_bcsq_row11 h r 6 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_7 (h r : ℝ) : ZPN209.bcsq h r 11 (7 : Fin 24) = tab_bcsq_row11 h r 7 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_8 (h r : ℝ) : ZPN209.bcsq h r 11 (8 : Fin 24) = tab_bcsq_row11 h r 8 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_9 (h r : ℝ) : ZPN209.bcsq h r 11 (9 : Fin 24) = tab_bcsq_row11 h r 9 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_10 (h r : ℝ) : ZPN209.bcsq h r 11 (10 : Fin 24) = tab_bcsq_row11 h r 10 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_11 (h r : ℝ) : ZPN209.bcsq h r 11 (11 : Fin 24) = tab_bcsq_row11 h r 11 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_12 (h r : ℝ) : ZPN209.bcsq h r 11 (12 : Fin 24) = tab_bcsq_row11 h r 12 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_13 (h r : ℝ) : ZPN209.bcsq h r 11 (13 : Fin 24) = tab_bcsq_row11 h r 13 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_14 (h r : ℝ) : ZPN209.bcsq h r 11 (14 : Fin 24) = tab_bcsq_row11 h r 14 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_15 (h r : ℝ) : ZPN209.bcsq h r 11 (15 : Fin 24) = tab_bcsq_row11 h r 15 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_16 (h r : ℝ) : ZPN209.bcsq h r 11 (16 : Fin 24) = tab_bcsq_row11 h r 16 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_17 (h r : ℝ) : ZPN209.bcsq h r 11 (17 : Fin 24) = tab_bcsq_row11 h r 17 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_18 (h r : ℝ) : ZPN209.bcsq h r 11 (18 : Fin 24) = tab_bcsq_row11 h r 18 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_19 (h r : ℝ) : ZPN209.bcsq h r 11 (19 : Fin 24) = tab_bcsq_row11 h r 19 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_20 (h r : ℝ) : ZPN209.bcsq h r 11 (20 : Fin 24) = tab_bcsq_row11 h r 20 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_21 (h r : ℝ) : ZPN209.bcsq h r 11 (21 : Fin 24) = tab_bcsq_row11 h r 21 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_22 (h r : ℝ) : ZPN209.bcsq h r 11 (22 : Fin 24) = tab_bcsq_row11 h r 22 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11_col_23 (h r : ℝ) : ZPN209.bcsq h r 11 (23 : Fin 24) = tab_bcsq_row11 h r 23 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_11, bc_row_12, ZPN209.bc_row_19]
  norm_num [tab_bcsq_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, tab_bc_row12, ZPN209.tab_bc_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_11 (h r : ℝ) (j : Fin 24) : ZPN209.bcsq h r 11 j = tab_bcsq_row11 h r j := by
  fin_cases j
  · exact bcsq_row_11_col_0 h r
  · exact bcsq_row_11_col_1 h r
  · exact bcsq_row_11_col_2 h r
  · exact bcsq_row_11_col_3 h r
  · exact bcsq_row_11_col_4 h r
  · exact bcsq_row_11_col_5 h r
  · exact bcsq_row_11_col_6 h r
  · exact bcsq_row_11_col_7 h r
  · exact bcsq_row_11_col_8 h r
  · exact bcsq_row_11_col_9 h r
  · exact bcsq_row_11_col_10 h r
  · exact bcsq_row_11_col_11 h r
  · exact bcsq_row_11_col_12 h r
  · exact bcsq_row_11_col_13 h r
  · exact bcsq_row_11_col_14 h r
  · exact bcsq_row_11_col_15 h r
  · exact bcsq_row_11_col_16 h r
  · exact bcsq_row_11_col_17 h r
  · exact bcsq_row_11_col_18 h r
  · exact bcsq_row_11_col_19 h r
  · exact bcsq_row_11_col_20 h r
  · exact bcsq_row_11_col_21 h r
  · exact bcsq_row_11_col_22 h r
  · exact bcsq_row_11_col_23 h r

theorem nn_row_11_col_0 (h r : ℝ) : ZPN209.nn h r 11 (0 : Fin 24) = tab_nn_row11 h r 0 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_1 (h r : ℝ) : ZPN209.nn h r 11 (1 : Fin 24) = tab_nn_row11 h r 1 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_2 (h r : ℝ) : ZPN209.nn h r 11 (2 : Fin 24) = tab_nn_row11 h r 2 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_3 (h r : ℝ) : ZPN209.nn h r 11 (3 : Fin 24) = tab_nn_row11 h r 3 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_4 (h r : ℝ) : ZPN209.nn h r 11 (4 : Fin 24) = tab_nn_row11 h r 4 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_5 (h r : ℝ) : ZPN209.nn h r 11 (5 : Fin 24) = tab_nn_row11 h r 5 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_6 (h r : ℝ) : ZPN209.nn h r 11 (6 : Fin 24) = tab_nn_row11 h r 6 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_7 (h r : ℝ) : ZPN209.nn h r 11 (7 : Fin 24) = tab_nn_row11 h r 7 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_8 (h r : ℝ) : ZPN209.nn h r 11 (8 : Fin 24) = tab_nn_row11 h r 8 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_9 (h r : ℝ) : ZPN209.nn h r 11 (9 : Fin 24) = tab_nn_row11 h r 9 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_10 (h r : ℝ) : ZPN209.nn h r 11 (10 : Fin 24) = tab_nn_row11 h r 10 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_11 (h r : ℝ) : ZPN209.nn h r 11 (11 : Fin 24) = tab_nn_row11 h r 11 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_12 (h r : ℝ) : ZPN209.nn h r 11 (12 : Fin 24) = tab_nn_row11 h r 12 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_13 (h r : ℝ) : ZPN209.nn h r 11 (13 : Fin 24) = tab_nn_row11 h r 13 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_14 (h r : ℝ) : ZPN209.nn h r 11 (14 : Fin 24) = tab_nn_row11 h r 14 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_15 (h r : ℝ) : ZPN209.nn h r 11 (15 : Fin 24) = tab_nn_row11 h r 15 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_16 (h r : ℝ) : ZPN209.nn h r 11 (16 : Fin 24) = tab_nn_row11 h r 16 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_17 (h r : ℝ) : ZPN209.nn h r 11 (17 : Fin 24) = tab_nn_row11 h r 17 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_18 (h r : ℝ) : ZPN209.nn h r 11 (18 : Fin 24) = tab_nn_row11 h r 18 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_19 (h r : ℝ) : ZPN209.nn h r 11 (19 : Fin 24) = tab_nn_row11 h r 19 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_20 (h r : ℝ) : ZPN209.nn h r 11 (20 : Fin 24) = tab_nn_row11 h r 20 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_21 (h r : ℝ) : ZPN209.nn h r 11 (21 : Fin 24) = tab_nn_row11 h r 21 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_22 (h r : ℝ) : ZPN209.nn h r 11 (22 : Fin 24) = tab_nn_row11 h r 22 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11_col_23 (h r : ℝ) : ZPN209.nn h r 11 (23 : Fin 24) = tab_nn_row11 h r 23 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_11, ZPN209.bc_row_11, ZPN209.yl_row_11, xyl_row_11, xtx_row_11, xtt_row_11, xbc_row_11, yctx_row_11, ycbc_row_11, bcsq_row_11]
  norm_num [tab_nn_row11, ZPN209.tab_tt, ZPN209.tab_tt_row11, ZPN209.tab_bc, ZPN209.tab_bc_row11, ZPN209.tab_yl, ZPN209.tab_yl_row11, tab_xyl_row11, tab_xtx_row11, tab_xtt_row11, tab_xbc_row11, tab_yctx_row11, tab_ycbc_row11, tab_bcsq_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_11 (h r : ℝ) (j : Fin 24) : ZPN209.nn h r 11 j = tab_nn_row11 h r j := by
  fin_cases j
  · exact nn_row_11_col_0 h r
  · exact nn_row_11_col_1 h r
  · exact nn_row_11_col_2 h r
  · exact nn_row_11_col_3 h r
  · exact nn_row_11_col_4 h r
  · exact nn_row_11_col_5 h r
  · exact nn_row_11_col_6 h r
  · exact nn_row_11_col_7 h r
  · exact nn_row_11_col_8 h r
  · exact nn_row_11_col_9 h r
  · exact nn_row_11_col_10 h r
  · exact nn_row_11_col_11 h r
  · exact nn_row_11_col_12 h r
  · exact nn_row_11_col_13 h r
  · exact nn_row_11_col_14 h r
  · exact nn_row_11_col_15 h r
  · exact nn_row_11_col_16 h r
  · exact nn_row_11_col_17 h r
  · exact nn_row_11_col_18 h r
  · exact nn_row_11_col_19 h r
  · exact nn_row_11_col_20 h r
  · exact nn_row_11_col_21 h r
  · exact nn_row_11_col_22 h r
  · exact nn_row_11_col_23 h r

theorem dd_row_11_col_0 (h r : ℝ) : ZPN209.dd h r 11 (0 : Fin 24) = tab_dd_row11 h r 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_1 (h r : ℝ) : ZPN209.dd h r 11 (1 : Fin 24) = tab_dd_row11 h r 1 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_2 (h r : ℝ) : ZPN209.dd h r 11 (2 : Fin 24) = tab_dd_row11 h r 2 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_3 (h r : ℝ) : ZPN209.dd h r 11 (3 : Fin 24) = tab_dd_row11 h r 3 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_4 (h r : ℝ) : ZPN209.dd h r 11 (4 : Fin 24) = tab_dd_row11 h r 4 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_5 (h r : ℝ) : ZPN209.dd h r 11 (5 : Fin 24) = tab_dd_row11 h r 5 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_6 (h r : ℝ) : ZPN209.dd h r 11 (6 : Fin 24) = tab_dd_row11 h r 6 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_7 (h r : ℝ) : ZPN209.dd h r 11 (7 : Fin 24) = tab_dd_row11 h r 7 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_8 (h r : ℝ) : ZPN209.dd h r 11 (8 : Fin 24) = tab_dd_row11 h r 8 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_9 (h r : ℝ) : ZPN209.dd h r 11 (9 : Fin 24) = tab_dd_row11 h r 9 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_10 (h r : ℝ) : ZPN209.dd h r 11 (10 : Fin 24) = tab_dd_row11 h r 10 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_11 (h r : ℝ) : ZPN209.dd h r 11 (11 : Fin 24) = tab_dd_row11 h r 11 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_12 (h r : ℝ) : ZPN209.dd h r 11 (12 : Fin 24) = tab_dd_row11 h r 12 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_13 (h r : ℝ) : ZPN209.dd h r 11 (13 : Fin 24) = tab_dd_row11 h r 13 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_14 (h r : ℝ) : ZPN209.dd h r 11 (14 : Fin 24) = tab_dd_row11 h r 14 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_15 (h r : ℝ) : ZPN209.dd h r 11 (15 : Fin 24) = tab_dd_row11 h r 15 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_16 (h r : ℝ) : ZPN209.dd h r 11 (16 : Fin 24) = tab_dd_row11 h r 16 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_17 (h r : ℝ) : ZPN209.dd h r 11 (17 : Fin 24) = tab_dd_row11 h r 17 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_18 (h r : ℝ) : ZPN209.dd h r 11 (18 : Fin 24) = tab_dd_row11 h r 18 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_19 (h r : ℝ) : ZPN209.dd h r 11 (19 : Fin 24) = tab_dd_row11 h r 19 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_20 (h r : ℝ) : ZPN209.dd h r 11 (20 : Fin 24) = tab_dd_row11 h r 20 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_21 (h r : ℝ) : ZPN209.dd h r 11 (21 : Fin 24) = tab_dd_row11 h r 21 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_22 (h r : ℝ) : ZPN209.dd h r 11 (22 : Fin 24) = tab_dd_row11 h r 22 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11_col_23 (h r : ℝ) : ZPN209.dd h r 11 (23 : Fin 24) = tab_dd_row11 h r 23 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_11, jj_row_11, hsq_row_11, nn_row_11]
  norm_num [tab_dd_row11, tab_gram_row11, tab_jj_row11, tab_hsq_row11, tab_nn_row11, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_11 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 11 j = tab_dd_row11 h r j := by
  fin_cases j
  · exact dd_row_11_col_0 h r
  · exact dd_row_11_col_1 h r
  · exact dd_row_11_col_2 h r
  · exact dd_row_11_col_3 h r
  · exact dd_row_11_col_4 h r
  · exact dd_row_11_col_5 h r
  · exact dd_row_11_col_6 h r
  · exact dd_row_11_col_7 h r
  · exact dd_row_11_col_8 h r
  · exact dd_row_11_col_9 h r
  · exact dd_row_11_col_10 h r
  · exact dd_row_11_col_11 h r
  · exact dd_row_11_col_12 h r
  · exact dd_row_11_col_13 h r
  · exact dd_row_11_col_14 h r
  · exact dd_row_11_col_15 h r
  · exact dd_row_11_col_16 h r
  · exact dd_row_11_col_17 h r
  · exact dd_row_11_col_18 h r
  · exact dd_row_11_col_19 h r
  · exact dd_row_11_col_20 h r
  · exact dd_row_11_col_21 h r
  · exact dd_row_11_col_22 h r
  · exact dd_row_11_col_23 h r
end ZPN3Rows214
