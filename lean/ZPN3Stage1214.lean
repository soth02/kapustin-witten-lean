import ZPN3Stage0214
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
open ZPN209
namespace ZPN3Rows214
theorem gram_row_10_col_0 (h r : ℝ) : ZPN209.gram h r 10 (0 : Fin 24) = tab_gram_row10 h r 0 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_1 (h r : ℝ) : ZPN209.gram h r 10 (1 : Fin 24) = tab_gram_row10 h r 1 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_2 (h r : ℝ) : ZPN209.gram h r 10 (2 : Fin 24) = tab_gram_row10 h r 2 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_3 (h r : ℝ) : ZPN209.gram h r 10 (3 : Fin 24) = tab_gram_row10 h r 3 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_4 (h r : ℝ) : ZPN209.gram h r 10 (4 : Fin 24) = tab_gram_row10 h r 4 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_5 (h r : ℝ) : ZPN209.gram h r 10 (5 : Fin 24) = tab_gram_row10 h r 5 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_6 (h r : ℝ) : ZPN209.gram h r 10 (6 : Fin 24) = tab_gram_row10 h r 6 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_7 (h r : ℝ) : ZPN209.gram h r 10 (7 : Fin 24) = tab_gram_row10 h r 7 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_8 (h r : ℝ) : ZPN209.gram h r 10 (8 : Fin 24) = tab_gram_row10 h r 8 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_9 (h r : ℝ) : ZPN209.gram h r 10 (9 : Fin 24) = tab_gram_row10 h r 9 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_10 (h r : ℝ) : ZPN209.gram h r 10 (10 : Fin 24) = tab_gram_row10 h r 10 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_11 (h r : ℝ) : ZPN209.gram h r 10 (11 : Fin 24) = tab_gram_row10 h r 11 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_12 (h r : ℝ) : ZPN209.gram h r 10 (12 : Fin 24) = tab_gram_row10 h r 12 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_13 (h r : ℝ) : ZPN209.gram h r 10 (13 : Fin 24) = tab_gram_row10 h r 13 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_14 (h r : ℝ) : ZPN209.gram h r 10 (14 : Fin 24) = tab_gram_row10 h r 14 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_15 (h r : ℝ) : ZPN209.gram h r 10 (15 : Fin 24) = tab_gram_row10 h r 15 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_16 (h r : ℝ) : ZPN209.gram h r 10 (16 : Fin 24) = tab_gram_row10 h r 16 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_17 (h r : ℝ) : ZPN209.gram h r 10 (17 : Fin 24) = tab_gram_row10 h r 17 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_18 (h r : ℝ) : ZPN209.gram h r 10 (18 : Fin 24) = tab_gram_row10 h r 18 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_19 (h r : ℝ) : ZPN209.gram h r 10 (19 : Fin 24) = tab_gram_row10 h r 19 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_20 (h r : ℝ) : ZPN209.gram h r 10 (20 : Fin 24) = tab_gram_row10 h r 20 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_21 (h r : ℝ) : ZPN209.gram h r 10 (21 : Fin 24) = tab_gram_row10 h r 21 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_22 (h r : ℝ) : ZPN209.gram h r 10 (22 : Fin 24) = tab_gram_row10 h r 22 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10_col_23 (h r : ℝ) : ZPN209.gram h r 10 (23 : Fin 24) = tab_gram_row10 h r 23 := by
  simp only [ZPN209.gram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.aa_row_0, ZPN209.aa_row_1, ZPN209.aa_row_2, ZPN209.aa_row_3, ZPN209.aa_row_4, ZPN209.aa_row_5, ZPN209.aa_row_6, ZPN209.aa_row_7, ZPN209.aa_row_8, ZPN209.aa_row_9, ZPN209.aa_row_10, ZPN209.aa_row_11, ZPN209.aa_row_12, ZPN209.aa_row_13, ZPN209.aa_row_14, ZPN209.aa_row_15, ZPN209.aa_row_16, ZPN209.aa_row_17, ZPN209.aa_row_18, ZPN209.aa_row_19, ZPN209.aa_row_20, ZPN209.aa_row_21, ZPN209.aa_row_22, ZPN209.aa_row_23]
  norm_num [tab_gram_row10, ZPN209.tab_aa, ZPN209.tab_aa_row0, ZPN209.tab_aa_row1, ZPN209.tab_aa_row2, ZPN209.tab_aa_row3, ZPN209.tab_aa_row4, ZPN209.tab_aa_row5, ZPN209.tab_aa_row6, ZPN209.tab_aa_row7, ZPN209.tab_aa_row8, ZPN209.tab_aa_row9, ZPN209.tab_aa_row10, ZPN209.tab_aa_row11, ZPN209.tab_aa_row12, ZPN209.tab_aa_row13, ZPN209.tab_aa_row14, ZPN209.tab_aa_row15, ZPN209.tab_aa_row16, ZPN209.tab_aa_row17, ZPN209.tab_aa_row18, ZPN209.tab_aa_row19, ZPN209.tab_aa_row20, ZPN209.tab_aa_row21, ZPN209.tab_aa_row22, ZPN209.tab_aa_row23, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row_10 (h r : ℝ) (j : Fin 24) : ZPN209.gram h r 10 j = tab_gram_row10 h r j := by
  fin_cases j
  · exact gram_row_10_col_0 h r
  · exact gram_row_10_col_1 h r
  · exact gram_row_10_col_2 h r
  · exact gram_row_10_col_3 h r
  · exact gram_row_10_col_4 h r
  · exact gram_row_10_col_5 h r
  · exact gram_row_10_col_6 h r
  · exact gram_row_10_col_7 h r
  · exact gram_row_10_col_8 h r
  · exact gram_row_10_col_9 h r
  · exact gram_row_10_col_10 h r
  · exact gram_row_10_col_11 h r
  · exact gram_row_10_col_12 h r
  · exact gram_row_10_col_13 h r
  · exact gram_row_10_col_14 h r
  · exact gram_row_10_col_15 h r
  · exact gram_row_10_col_16 h r
  · exact gram_row_10_col_17 h r
  · exact gram_row_10_col_18 h r
  · exact gram_row_10_col_19 h r
  · exact gram_row_10_col_20 h r
  · exact gram_row_10_col_21 h r
  · exact gram_row_10_col_22 h r
  · exact gram_row_10_col_23 h r

theorem xyl_row_10_col_0 (h r : ℝ) : ZPN209.xyl h r 10 (0 : Fin 24) = tab_xyl_row10 h r 0 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_1 (h r : ℝ) : ZPN209.xyl h r 10 (1 : Fin 24) = tab_xyl_row10 h r 1 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_2 (h r : ℝ) : ZPN209.xyl h r 10 (2 : Fin 24) = tab_xyl_row10 h r 2 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_3 (h r : ℝ) : ZPN209.xyl h r 10 (3 : Fin 24) = tab_xyl_row10 h r 3 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_4 (h r : ℝ) : ZPN209.xyl h r 10 (4 : Fin 24) = tab_xyl_row10 h r 4 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_5 (h r : ℝ) : ZPN209.xyl h r 10 (5 : Fin 24) = tab_xyl_row10 h r 5 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_6 (h r : ℝ) : ZPN209.xyl h r 10 (6 : Fin 24) = tab_xyl_row10 h r 6 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_7 (h r : ℝ) : ZPN209.xyl h r 10 (7 : Fin 24) = tab_xyl_row10 h r 7 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_8 (h r : ℝ) : ZPN209.xyl h r 10 (8 : Fin 24) = tab_xyl_row10 h r 8 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_9 (h r : ℝ) : ZPN209.xyl h r 10 (9 : Fin 24) = tab_xyl_row10 h r 9 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_10 (h r : ℝ) : ZPN209.xyl h r 10 (10 : Fin 24) = tab_xyl_row10 h r 10 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_11 (h r : ℝ) : ZPN209.xyl h r 10 (11 : Fin 24) = tab_xyl_row10 h r 11 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_12 (h r : ℝ) : ZPN209.xyl h r 10 (12 : Fin 24) = tab_xyl_row10 h r 12 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_13 (h r : ℝ) : ZPN209.xyl h r 10 (13 : Fin 24) = tab_xyl_row10 h r 13 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_14 (h r : ℝ) : ZPN209.xyl h r 10 (14 : Fin 24) = tab_xyl_row10 h r 14 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_15 (h r : ℝ) : ZPN209.xyl h r 10 (15 : Fin 24) = tab_xyl_row10 h r 15 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_16 (h r : ℝ) : ZPN209.xyl h r 10 (16 : Fin 24) = tab_xyl_row10 h r 16 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_17 (h r : ℝ) : ZPN209.xyl h r 10 (17 : Fin 24) = tab_xyl_row10 h r 17 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_18 (h r : ℝ) : ZPN209.xyl h r 10 (18 : Fin 24) = tab_xyl_row10 h r 18 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_19 (h r : ℝ) : ZPN209.xyl h r 10 (19 : Fin 24) = tab_xyl_row10 h r 19 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_20 (h r : ℝ) : ZPN209.xyl h r 10 (20 : Fin 24) = tab_xyl_row10 h r 20 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_21 (h r : ℝ) : ZPN209.xyl h r 10 (21 : Fin 24) = tab_xyl_row10 h r 21 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_22 (h r : ℝ) : ZPN209.xyl h r 10 (22 : Fin 24) = tab_xyl_row10 h r 22 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10_col_23 (h r : ℝ) : ZPN209.xyl h r 10 (23 : Fin 24) = tab_xyl_row10 h r 23 := by
  simp only [ZPN209.xyl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.yl_row_1]
  norm_num [tab_xyl_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_yl, ZPN209.tab_yl_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xyl_row_10 (h r : ℝ) (j : Fin 24) : ZPN209.xyl h r 10 j = tab_xyl_row10 h r j := by
  fin_cases j
  · exact xyl_row_10_col_0 h r
  · exact xyl_row_10_col_1 h r
  · exact xyl_row_10_col_2 h r
  · exact xyl_row_10_col_3 h r
  · exact xyl_row_10_col_4 h r
  · exact xyl_row_10_col_5 h r
  · exact xyl_row_10_col_6 h r
  · exact xyl_row_10_col_7 h r
  · exact xyl_row_10_col_8 h r
  · exact xyl_row_10_col_9 h r
  · exact xyl_row_10_col_10 h r
  · exact xyl_row_10_col_11 h r
  · exact xyl_row_10_col_12 h r
  · exact xyl_row_10_col_13 h r
  · exact xyl_row_10_col_14 h r
  · exact xyl_row_10_col_15 h r
  · exact xyl_row_10_col_16 h r
  · exact xyl_row_10_col_17 h r
  · exact xyl_row_10_col_18 h r
  · exact xyl_row_10_col_19 h r
  · exact xyl_row_10_col_20 h r
  · exact xyl_row_10_col_21 h r
  · exact xyl_row_10_col_22 h r
  · exact xyl_row_10_col_23 h r

theorem xtx_row_10_col_0 (h r : ℝ) : ZPN209.xtx h r 10 (0 : Fin 24) = tab_xtx_row10 h r 0 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_1 (h r : ℝ) : ZPN209.xtx h r 10 (1 : Fin 24) = tab_xtx_row10 h r 1 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_2 (h r : ℝ) : ZPN209.xtx h r 10 (2 : Fin 24) = tab_xtx_row10 h r 2 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_3 (h r : ℝ) : ZPN209.xtx h r 10 (3 : Fin 24) = tab_xtx_row10 h r 3 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_4 (h r : ℝ) : ZPN209.xtx h r 10 (4 : Fin 24) = tab_xtx_row10 h r 4 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_5 (h r : ℝ) : ZPN209.xtx h r 10 (5 : Fin 24) = tab_xtx_row10 h r 5 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_6 (h r : ℝ) : ZPN209.xtx h r 10 (6 : Fin 24) = tab_xtx_row10 h r 6 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_7 (h r : ℝ) : ZPN209.xtx h r 10 (7 : Fin 24) = tab_xtx_row10 h r 7 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_8 (h r : ℝ) : ZPN209.xtx h r 10 (8 : Fin 24) = tab_xtx_row10 h r 8 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_9 (h r : ℝ) : ZPN209.xtx h r 10 (9 : Fin 24) = tab_xtx_row10 h r 9 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_10 (h r : ℝ) : ZPN209.xtx h r 10 (10 : Fin 24) = tab_xtx_row10 h r 10 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_11 (h r : ℝ) : ZPN209.xtx h r 10 (11 : Fin 24) = tab_xtx_row10 h r 11 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_12 (h r : ℝ) : ZPN209.xtx h r 10 (12 : Fin 24) = tab_xtx_row10 h r 12 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_13 (h r : ℝ) : ZPN209.xtx h r 10 (13 : Fin 24) = tab_xtx_row10 h r 13 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_14 (h r : ℝ) : ZPN209.xtx h r 10 (14 : Fin 24) = tab_xtx_row10 h r 14 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_15 (h r : ℝ) : ZPN209.xtx h r 10 (15 : Fin 24) = tab_xtx_row10 h r 15 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_16 (h r : ℝ) : ZPN209.xtx h r 10 (16 : Fin 24) = tab_xtx_row10 h r 16 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_17 (h r : ℝ) : ZPN209.xtx h r 10 (17 : Fin 24) = tab_xtx_row10 h r 17 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_18 (h r : ℝ) : ZPN209.xtx h r 10 (18 : Fin 24) = tab_xtx_row10 h r 18 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_19 (h r : ℝ) : ZPN209.xtx h r 10 (19 : Fin 24) = tab_xtx_row10 h r 19 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_20 (h r : ℝ) : ZPN209.xtx h r 10 (20 : Fin 24) = tab_xtx_row10 h r 20 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_21 (h r : ℝ) : ZPN209.xtx h r 10 (21 : Fin 24) = tab_xtx_row10 h r 21 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_22 (h r : ℝ) : ZPN209.xtx h r 10 (22 : Fin 24) = tab_xtx_row10 h r 22 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10_col_23 (h r : ℝ) : ZPN209.xtx h r 10 (23 : Fin 24) = tab_xtx_row10 h r 23 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tx_row_1]
  norm_num [tab_xtx_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tx, ZPN209.tab_tx_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtx_row_10 (h r : ℝ) (j : Fin 24) : ZPN209.xtx h r 10 j = tab_xtx_row10 h r j := by
  fin_cases j
  · exact xtx_row_10_col_0 h r
  · exact xtx_row_10_col_1 h r
  · exact xtx_row_10_col_2 h r
  · exact xtx_row_10_col_3 h r
  · exact xtx_row_10_col_4 h r
  · exact xtx_row_10_col_5 h r
  · exact xtx_row_10_col_6 h r
  · exact xtx_row_10_col_7 h r
  · exact xtx_row_10_col_8 h r
  · exact xtx_row_10_col_9 h r
  · exact xtx_row_10_col_10 h r
  · exact xtx_row_10_col_11 h r
  · exact xtx_row_10_col_12 h r
  · exact xtx_row_10_col_13 h r
  · exact xtx_row_10_col_14 h r
  · exact xtx_row_10_col_15 h r
  · exact xtx_row_10_col_16 h r
  · exact xtx_row_10_col_17 h r
  · exact xtx_row_10_col_18 h r
  · exact xtx_row_10_col_19 h r
  · exact xtx_row_10_col_20 h r
  · exact xtx_row_10_col_21 h r
  · exact xtx_row_10_col_22 h r
  · exact xtx_row_10_col_23 h r

theorem xtt_row_10_col_0 (h r : ℝ) : ZPN209.xtt h r 10 (0 : Fin 24) = tab_xtt_row10 h r 0 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_1 (h r : ℝ) : ZPN209.xtt h r 10 (1 : Fin 24) = tab_xtt_row10 h r 1 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_2 (h r : ℝ) : ZPN209.xtt h r 10 (2 : Fin 24) = tab_xtt_row10 h r 2 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_3 (h r : ℝ) : ZPN209.xtt h r 10 (3 : Fin 24) = tab_xtt_row10 h r 3 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_4 (h r : ℝ) : ZPN209.xtt h r 10 (4 : Fin 24) = tab_xtt_row10 h r 4 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_5 (h r : ℝ) : ZPN209.xtt h r 10 (5 : Fin 24) = tab_xtt_row10 h r 5 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_6 (h r : ℝ) : ZPN209.xtt h r 10 (6 : Fin 24) = tab_xtt_row10 h r 6 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_7 (h r : ℝ) : ZPN209.xtt h r 10 (7 : Fin 24) = tab_xtt_row10 h r 7 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_8 (h r : ℝ) : ZPN209.xtt h r 10 (8 : Fin 24) = tab_xtt_row10 h r 8 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_9 (h r : ℝ) : ZPN209.xtt h r 10 (9 : Fin 24) = tab_xtt_row10 h r 9 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_10 (h r : ℝ) : ZPN209.xtt h r 10 (10 : Fin 24) = tab_xtt_row10 h r 10 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_11 (h r : ℝ) : ZPN209.xtt h r 10 (11 : Fin 24) = tab_xtt_row10 h r 11 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_12 (h r : ℝ) : ZPN209.xtt h r 10 (12 : Fin 24) = tab_xtt_row10 h r 12 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_13 (h r : ℝ) : ZPN209.xtt h r 10 (13 : Fin 24) = tab_xtt_row10 h r 13 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_14 (h r : ℝ) : ZPN209.xtt h r 10 (14 : Fin 24) = tab_xtt_row10 h r 14 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_15 (h r : ℝ) : ZPN209.xtt h r 10 (15 : Fin 24) = tab_xtt_row10 h r 15 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_16 (h r : ℝ) : ZPN209.xtt h r 10 (16 : Fin 24) = tab_xtt_row10 h r 16 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_17 (h r : ℝ) : ZPN209.xtt h r 10 (17 : Fin 24) = tab_xtt_row10 h r 17 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_18 (h r : ℝ) : ZPN209.xtt h r 10 (18 : Fin 24) = tab_xtt_row10 h r 18 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_19 (h r : ℝ) : ZPN209.xtt h r 10 (19 : Fin 24) = tab_xtt_row10 h r 19 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_20 (h r : ℝ) : ZPN209.xtt h r 10 (20 : Fin 24) = tab_xtt_row10 h r 20 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_21 (h r : ℝ) : ZPN209.xtt h r 10 (21 : Fin 24) = tab_xtt_row10 h r 21 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_22 (h r : ℝ) : ZPN209.xtt h r 10 (22 : Fin 24) = tab_xtt_row10 h r 22 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10_col_23 (h r : ℝ) : ZPN209.xtt h r 10 (23 : Fin 24) = tab_xtt_row10 h r 23 := by
  simp only [ZPN209.xtt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.tt_row_1]
  norm_num [tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xtt_row_10 (h r : ℝ) (j : Fin 24) : ZPN209.xtt h r 10 j = tab_xtt_row10 h r j := by
  fin_cases j
  · exact xtt_row_10_col_0 h r
  · exact xtt_row_10_col_1 h r
  · exact xtt_row_10_col_2 h r
  · exact xtt_row_10_col_3 h r
  · exact xtt_row_10_col_4 h r
  · exact xtt_row_10_col_5 h r
  · exact xtt_row_10_col_6 h r
  · exact xtt_row_10_col_7 h r
  · exact xtt_row_10_col_8 h r
  · exact xtt_row_10_col_9 h r
  · exact xtt_row_10_col_10 h r
  · exact xtt_row_10_col_11 h r
  · exact xtt_row_10_col_12 h r
  · exact xtt_row_10_col_13 h r
  · exact xtt_row_10_col_14 h r
  · exact xtt_row_10_col_15 h r
  · exact xtt_row_10_col_16 h r
  · exact xtt_row_10_col_17 h r
  · exact xtt_row_10_col_18 h r
  · exact xtt_row_10_col_19 h r
  · exact xtt_row_10_col_20 h r
  · exact xtt_row_10_col_21 h r
  · exact xtt_row_10_col_22 h r
  · exact xtt_row_10_col_23 h r

theorem jj_row_10_col_0 (h r : ℝ) : ZPN209.jj h r 10 (0 : Fin 24) = tab_jj_row10 h r 0 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_1 (h r : ℝ) : ZPN209.jj h r 10 (1 : Fin 24) = tab_jj_row10 h r 1 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_2 (h r : ℝ) : ZPN209.jj h r 10 (2 : Fin 24) = tab_jj_row10 h r 2 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_3 (h r : ℝ) : ZPN209.jj h r 10 (3 : Fin 24) = tab_jj_row10 h r 3 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_4 (h r : ℝ) : ZPN209.jj h r 10 (4 : Fin 24) = tab_jj_row10 h r 4 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_5 (h r : ℝ) : ZPN209.jj h r 10 (5 : Fin 24) = tab_jj_row10 h r 5 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_6 (h r : ℝ) : ZPN209.jj h r 10 (6 : Fin 24) = tab_jj_row10 h r 6 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_7 (h r : ℝ) : ZPN209.jj h r 10 (7 : Fin 24) = tab_jj_row10 h r 7 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_8 (h r : ℝ) : ZPN209.jj h r 10 (8 : Fin 24) = tab_jj_row10 h r 8 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_9 (h r : ℝ) : ZPN209.jj h r 10 (9 : Fin 24) = tab_jj_row10 h r 9 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_10 (h r : ℝ) : ZPN209.jj h r 10 (10 : Fin 24) = tab_jj_row10 h r 10 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_11 (h r : ℝ) : ZPN209.jj h r 10 (11 : Fin 24) = tab_jj_row10 h r 11 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_12 (h r : ℝ) : ZPN209.jj h r 10 (12 : Fin 24) = tab_jj_row10 h r 12 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_13 (h r : ℝ) : ZPN209.jj h r 10 (13 : Fin 24) = tab_jj_row10 h r 13 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_14 (h r : ℝ) : ZPN209.jj h r 10 (14 : Fin 24) = tab_jj_row10 h r 14 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_15 (h r : ℝ) : ZPN209.jj h r 10 (15 : Fin 24) = tab_jj_row10 h r 15 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_16 (h r : ℝ) : ZPN209.jj h r 10 (16 : Fin 24) = tab_jj_row10 h r 16 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_17 (h r : ℝ) : ZPN209.jj h r 10 (17 : Fin 24) = tab_jj_row10 h r 17 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_18 (h r : ℝ) : ZPN209.jj h r 10 (18 : Fin 24) = tab_jj_row10 h r 18 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_19 (h r : ℝ) : ZPN209.jj h r 10 (19 : Fin 24) = tab_jj_row10 h r 19 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_20 (h r : ℝ) : ZPN209.jj h r 10 (20 : Fin 24) = tab_jj_row10 h r 20 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_21 (h r : ℝ) : ZPN209.jj h r 10 (21 : Fin 24) = tab_jj_row10 h r 21 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_22 (h r : ℝ) : ZPN209.jj h r 10 (22 : Fin 24) = tab_jj_row10 h r 22 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10_col_23 (h r : ℝ) : ZPN209.jj h r 10 (23 : Fin 24) = tab_jj_row10 h r 23 := by
  simp only [ZPN209.jj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xyh_row_10, ZPN209.yh_row_10, xyl_row_10, ZPN209.yl_row_10, ZPN209.bb_row_10, ZPN209.xb_row_10, ZPN209.tx_row_10, ZPN209.tt_row_10, xtx_row_10, xtt_row_10, ZPN209.xx_row_10]
  norm_num [tab_jj_row10, ZPN209.tab_xyh, ZPN209.tab_xyh_row10, ZPN209.tab_yh, ZPN209.tab_yh_row10, tab_xyl_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, ZPN209.tab_bb, ZPN209.tab_bb_row10, ZPN209.tab_xb, ZPN209.tab_xb_row10, ZPN209.tab_tx, ZPN209.tab_tx_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, tab_xtx_row10, tab_xtt_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem jj_row_10 (h r : ℝ) (j : Fin 24) : ZPN209.jj h r 10 j = tab_jj_row10 h r j := by
  fin_cases j
  · exact jj_row_10_col_0 h r
  · exact jj_row_10_col_1 h r
  · exact jj_row_10_col_2 h r
  · exact jj_row_10_col_3 h r
  · exact jj_row_10_col_4 h r
  · exact jj_row_10_col_5 h r
  · exact jj_row_10_col_6 h r
  · exact jj_row_10_col_7 h r
  · exact jj_row_10_col_8 h r
  · exact jj_row_10_col_9 h r
  · exact jj_row_10_col_10 h r
  · exact jj_row_10_col_11 h r
  · exact jj_row_10_col_12 h r
  · exact jj_row_10_col_13 h r
  · exact jj_row_10_col_14 h r
  · exact jj_row_10_col_15 h r
  · exact jj_row_10_col_16 h r
  · exact jj_row_10_col_17 h r
  · exact jj_row_10_col_18 h r
  · exact jj_row_10_col_19 h r
  · exact jj_row_10_col_20 h r
  · exact jj_row_10_col_21 h r
  · exact jj_row_10_col_22 h r
  · exact jj_row_10_col_23 h r

theorem hsq_row_10_col_0 (h r : ℝ) : ZPN209.hsq h r 10 (0 : Fin 24) = tab_hsq_row10 h r 0 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_1 (h r : ℝ) : ZPN209.hsq h r 10 (1 : Fin 24) = tab_hsq_row10 h r 1 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_2 (h r : ℝ) : ZPN209.hsq h r 10 (2 : Fin 24) = tab_hsq_row10 h r 2 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_3 (h r : ℝ) : ZPN209.hsq h r 10 (3 : Fin 24) = tab_hsq_row10 h r 3 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_4 (h r : ℝ) : ZPN209.hsq h r 10 (4 : Fin 24) = tab_hsq_row10 h r 4 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_5 (h r : ℝ) : ZPN209.hsq h r 10 (5 : Fin 24) = tab_hsq_row10 h r 5 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_6 (h r : ℝ) : ZPN209.hsq h r 10 (6 : Fin 24) = tab_hsq_row10 h r 6 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_7 (h r : ℝ) : ZPN209.hsq h r 10 (7 : Fin 24) = tab_hsq_row10 h r 7 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_8 (h r : ℝ) : ZPN209.hsq h r 10 (8 : Fin 24) = tab_hsq_row10 h r 8 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_9 (h r : ℝ) : ZPN209.hsq h r 10 (9 : Fin 24) = tab_hsq_row10 h r 9 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_10 (h r : ℝ) : ZPN209.hsq h r 10 (10 : Fin 24) = tab_hsq_row10 h r 10 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_11 (h r : ℝ) : ZPN209.hsq h r 10 (11 : Fin 24) = tab_hsq_row10 h r 11 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_12 (h r : ℝ) : ZPN209.hsq h r 10 (12 : Fin 24) = tab_hsq_row10 h r 12 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_13 (h r : ℝ) : ZPN209.hsq h r 10 (13 : Fin 24) = tab_hsq_row10 h r 13 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_14 (h r : ℝ) : ZPN209.hsq h r 10 (14 : Fin 24) = tab_hsq_row10 h r 14 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_15 (h r : ℝ) : ZPN209.hsq h r 10 (15 : Fin 24) = tab_hsq_row10 h r 15 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_16 (h r : ℝ) : ZPN209.hsq h r 10 (16 : Fin 24) = tab_hsq_row10 h r 16 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_17 (h r : ℝ) : ZPN209.hsq h r 10 (17 : Fin 24) = tab_hsq_row10 h r 17 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_18 (h r : ℝ) : ZPN209.hsq h r 10 (18 : Fin 24) = tab_hsq_row10 h r 18 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_19 (h r : ℝ) : ZPN209.hsq h r 10 (19 : Fin 24) = tab_hsq_row10 h r 19 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_20 (h r : ℝ) : ZPN209.hsq h r 10 (20 : Fin 24) = tab_hsq_row10 h r 20 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_21 (h r : ℝ) : ZPN209.hsq h r 10 (21 : Fin 24) = tab_hsq_row10 h r 21 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_22 (h r : ℝ) : ZPN209.hsq h r 10 (22 : Fin 24) = tab_hsq_row10 h r 22 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10_col_23 (h r : ℝ) : ZPN209.hsq h r 10 (23 : Fin 24) = tab_hsq_row10 h r 23 := by
  simp only [ZPN209.hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.hh_row_10, ZPN209.hh_row_11, ZPN209.hh_row_19]
  norm_num [tab_hsq_row10, ZPN209.tab_hh, ZPN209.tab_hh_row10, ZPN209.tab_hh_row11, ZPN209.tab_hh_row19, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hsq_row_10 (h r : ℝ) (j : Fin 24) : ZPN209.hsq h r 10 j = tab_hsq_row10 h r j := by
  fin_cases j
  · exact hsq_row_10_col_0 h r
  · exact hsq_row_10_col_1 h r
  · exact hsq_row_10_col_2 h r
  · exact hsq_row_10_col_3 h r
  · exact hsq_row_10_col_4 h r
  · exact hsq_row_10_col_5 h r
  · exact hsq_row_10_col_6 h r
  · exact hsq_row_10_col_7 h r
  · exact hsq_row_10_col_8 h r
  · exact hsq_row_10_col_9 h r
  · exact hsq_row_10_col_10 h r
  · exact hsq_row_10_col_11 h r
  · exact hsq_row_10_col_12 h r
  · exact hsq_row_10_col_13 h r
  · exact hsq_row_10_col_14 h r
  · exact hsq_row_10_col_15 h r
  · exact hsq_row_10_col_16 h r
  · exact hsq_row_10_col_17 h r
  · exact hsq_row_10_col_18 h r
  · exact hsq_row_10_col_19 h r
  · exact hsq_row_10_col_20 h r
  · exact hsq_row_10_col_21 h r
  · exact hsq_row_10_col_22 h r
  · exact hsq_row_10_col_23 h r

theorem xbc_row_10_col_0 (h r : ℝ) : ZPN209.xbc h r 10 (0 : Fin 24) = tab_xbc_row10 h r 0 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_1 (h r : ℝ) : ZPN209.xbc h r 10 (1 : Fin 24) = tab_xbc_row10 h r 1 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_2 (h r : ℝ) : ZPN209.xbc h r 10 (2 : Fin 24) = tab_xbc_row10 h r 2 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_3 (h r : ℝ) : ZPN209.xbc h r 10 (3 : Fin 24) = tab_xbc_row10 h r 3 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_4 (h r : ℝ) : ZPN209.xbc h r 10 (4 : Fin 24) = tab_xbc_row10 h r 4 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_5 (h r : ℝ) : ZPN209.xbc h r 10 (5 : Fin 24) = tab_xbc_row10 h r 5 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_6 (h r : ℝ) : ZPN209.xbc h r 10 (6 : Fin 24) = tab_xbc_row10 h r 6 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_7 (h r : ℝ) : ZPN209.xbc h r 10 (7 : Fin 24) = tab_xbc_row10 h r 7 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_8 (h r : ℝ) : ZPN209.xbc h r 10 (8 : Fin 24) = tab_xbc_row10 h r 8 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_9 (h r : ℝ) : ZPN209.xbc h r 10 (9 : Fin 24) = tab_xbc_row10 h r 9 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_10 (h r : ℝ) : ZPN209.xbc h r 10 (10 : Fin 24) = tab_xbc_row10 h r 10 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_11 (h r : ℝ) : ZPN209.xbc h r 10 (11 : Fin 24) = tab_xbc_row10 h r 11 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_12 (h r : ℝ) : ZPN209.xbc h r 10 (12 : Fin 24) = tab_xbc_row10 h r 12 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_13 (h r : ℝ) : ZPN209.xbc h r 10 (13 : Fin 24) = tab_xbc_row10 h r 13 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_14 (h r : ℝ) : ZPN209.xbc h r 10 (14 : Fin 24) = tab_xbc_row10 h r 14 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_15 (h r : ℝ) : ZPN209.xbc h r 10 (15 : Fin 24) = tab_xbc_row10 h r 15 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_16 (h r : ℝ) : ZPN209.xbc h r 10 (16 : Fin 24) = tab_xbc_row10 h r 16 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_17 (h r : ℝ) : ZPN209.xbc h r 10 (17 : Fin 24) = tab_xbc_row10 h r 17 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_18 (h r : ℝ) : ZPN209.xbc h r 10 (18 : Fin 24) = tab_xbc_row10 h r 18 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_19 (h r : ℝ) : ZPN209.xbc h r 10 (19 : Fin 24) = tab_xbc_row10 h r 19 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_20 (h r : ℝ) : ZPN209.xbc h r 10 (20 : Fin 24) = tab_xbc_row10 h r 20 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_21 (h r : ℝ) : ZPN209.xbc h r 10 (21 : Fin 24) = tab_xbc_row10 h r 21 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_22 (h r : ℝ) : ZPN209.xbc h r 10 (22 : Fin 24) = tab_xbc_row10 h r 22 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10_col_23 (h r : ℝ) : ZPN209.xbc h r 10 (23 : Fin 24) = tab_xbc_row10 h r 23 := by
  simp only [ZPN209.xbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_10, ZPN209.bc_row_1]
  norm_num [tab_xbc_row10, ZPN209.tab_xx, ZPN209.tab_xx_row10, ZPN209.tab_bc, ZPN209.tab_bc_row1, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem xbc_row_10 (h r : ℝ) (j : Fin 24) : ZPN209.xbc h r 10 j = tab_xbc_row10 h r j := by
  fin_cases j
  · exact xbc_row_10_col_0 h r
  · exact xbc_row_10_col_1 h r
  · exact xbc_row_10_col_2 h r
  · exact xbc_row_10_col_3 h r
  · exact xbc_row_10_col_4 h r
  · exact xbc_row_10_col_5 h r
  · exact xbc_row_10_col_6 h r
  · exact xbc_row_10_col_7 h r
  · exact xbc_row_10_col_8 h r
  · exact xbc_row_10_col_9 h r
  · exact xbc_row_10_col_10 h r
  · exact xbc_row_10_col_11 h r
  · exact xbc_row_10_col_12 h r
  · exact xbc_row_10_col_13 h r
  · exact xbc_row_10_col_14 h r
  · exact xbc_row_10_col_15 h r
  · exact xbc_row_10_col_16 h r
  · exact xbc_row_10_col_17 h r
  · exact xbc_row_10_col_18 h r
  · exact xbc_row_10_col_19 h r
  · exact xbc_row_10_col_20 h r
  · exact xbc_row_10_col_21 h r
  · exact xbc_row_10_col_22 h r
  · exact xbc_row_10_col_23 h r

theorem ltx_row_4_col_0 (h r : ℝ) : ZPN209.ltx h r 4 (0 : Fin 24) = tab_ltx_row4 h r 0 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_1 (h r : ℝ) : ZPN209.ltx h r 4 (1 : Fin 24) = tab_ltx_row4 h r 1 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_2 (h r : ℝ) : ZPN209.ltx h r 4 (2 : Fin 24) = tab_ltx_row4 h r 2 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_3 (h r : ℝ) : ZPN209.ltx h r 4 (3 : Fin 24) = tab_ltx_row4 h r 3 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_4 (h r : ℝ) : ZPN209.ltx h r 4 (4 : Fin 24) = tab_ltx_row4 h r 4 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_5 (h r : ℝ) : ZPN209.ltx h r 4 (5 : Fin 24) = tab_ltx_row4 h r 5 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_6 (h r : ℝ) : ZPN209.ltx h r 4 (6 : Fin 24) = tab_ltx_row4 h r 6 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_7 (h r : ℝ) : ZPN209.ltx h r 4 (7 : Fin 24) = tab_ltx_row4 h r 7 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_8 (h r : ℝ) : ZPN209.ltx h r 4 (8 : Fin 24) = tab_ltx_row4 h r 8 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_9 (h r : ℝ) : ZPN209.ltx h r 4 (9 : Fin 24) = tab_ltx_row4 h r 9 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_10 (h r : ℝ) : ZPN209.ltx h r 4 (10 : Fin 24) = tab_ltx_row4 h r 10 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_11 (h r : ℝ) : ZPN209.ltx h r 4 (11 : Fin 24) = tab_ltx_row4 h r 11 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_12 (h r : ℝ) : ZPN209.ltx h r 4 (12 : Fin 24) = tab_ltx_row4 h r 12 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_13 (h r : ℝ) : ZPN209.ltx h r 4 (13 : Fin 24) = tab_ltx_row4 h r 13 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_14 (h r : ℝ) : ZPN209.ltx h r 4 (14 : Fin 24) = tab_ltx_row4 h r 14 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_15 (h r : ℝ) : ZPN209.ltx h r 4 (15 : Fin 24) = tab_ltx_row4 h r 15 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_16 (h r : ℝ) : ZPN209.ltx h r 4 (16 : Fin 24) = tab_ltx_row4 h r 16 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_17 (h r : ℝ) : ZPN209.ltx h r 4 (17 : Fin 24) = tab_ltx_row4 h r 17 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_18 (h r : ℝ) : ZPN209.ltx h r 4 (18 : Fin 24) = tab_ltx_row4 h r 18 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_19 (h r : ℝ) : ZPN209.ltx h r 4 (19 : Fin 24) = tab_ltx_row4 h r 19 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_20 (h r : ℝ) : ZPN209.ltx h r 4 (20 : Fin 24) = tab_ltx_row4 h r 20 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_21 (h r : ℝ) : ZPN209.ltx h r 4 (21 : Fin 24) = tab_ltx_row4 h r 21 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_22 (h r : ℝ) : ZPN209.ltx h r 4 (22 : Fin 24) = tab_ltx_row4 h r 22 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4_col_23 (h r : ℝ) : ZPN209.ltx h r 4 (23 : Fin 24) = tab_ltx_row4 h r 23 := by
  simp only [ZPN209.ltx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.tx_row_5]
  norm_num [tab_ltx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_tx, ZPN209.tab_tx_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ltx_row_4 (h r : ℝ) (j : Fin 24) : ZPN209.ltx h r 4 j = tab_ltx_row4 h r j := by
  fin_cases j
  · exact ltx_row_4_col_0 h r
  · exact ltx_row_4_col_1 h r
  · exact ltx_row_4_col_2 h r
  · exact ltx_row_4_col_3 h r
  · exact ltx_row_4_col_4 h r
  · exact ltx_row_4_col_5 h r
  · exact ltx_row_4_col_6 h r
  · exact ltx_row_4_col_7 h r
  · exact ltx_row_4_col_8 h r
  · exact ltx_row_4_col_9 h r
  · exact ltx_row_4_col_10 h r
  · exact ltx_row_4_col_11 h r
  · exact ltx_row_4_col_12 h r
  · exact ltx_row_4_col_13 h r
  · exact ltx_row_4_col_14 h r
  · exact ltx_row_4_col_15 h r
  · exact ltx_row_4_col_16 h r
  · exact ltx_row_4_col_17 h r
  · exact ltx_row_4_col_18 h r
  · exact ltx_row_4_col_19 h r
  · exact ltx_row_4_col_20 h r
  · exact ltx_row_4_col_21 h r
  · exact ltx_row_4_col_22 h r
  · exact ltx_row_4_col_23 h r

theorem txl_row_4_col_0 (h r : ℝ) : ZPN209.txl h r 4 (0 : Fin 24) = tab_txl_row4 h r 0 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_1 (h r : ℝ) : ZPN209.txl h r 4 (1 : Fin 24) = tab_txl_row4 h r 1 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_2 (h r : ℝ) : ZPN209.txl h r 4 (2 : Fin 24) = tab_txl_row4 h r 2 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_3 (h r : ℝ) : ZPN209.txl h r 4 (3 : Fin 24) = tab_txl_row4 h r 3 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_4 (h r : ℝ) : ZPN209.txl h r 4 (4 : Fin 24) = tab_txl_row4 h r 4 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_5 (h r : ℝ) : ZPN209.txl h r 4 (5 : Fin 24) = tab_txl_row4 h r 5 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_6 (h r : ℝ) : ZPN209.txl h r 4 (6 : Fin 24) = tab_txl_row4 h r 6 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_7 (h r : ℝ) : ZPN209.txl h r 4 (7 : Fin 24) = tab_txl_row4 h r 7 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_8 (h r : ℝ) : ZPN209.txl h r 4 (8 : Fin 24) = tab_txl_row4 h r 8 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_9 (h r : ℝ) : ZPN209.txl h r 4 (9 : Fin 24) = tab_txl_row4 h r 9 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_10 (h r : ℝ) : ZPN209.txl h r 4 (10 : Fin 24) = tab_txl_row4 h r 10 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_11 (h r : ℝ) : ZPN209.txl h r 4 (11 : Fin 24) = tab_txl_row4 h r 11 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_12 (h r : ℝ) : ZPN209.txl h r 4 (12 : Fin 24) = tab_txl_row4 h r 12 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_13 (h r : ℝ) : ZPN209.txl h r 4 (13 : Fin 24) = tab_txl_row4 h r 13 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_14 (h r : ℝ) : ZPN209.txl h r 4 (14 : Fin 24) = tab_txl_row4 h r 14 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_15 (h r : ℝ) : ZPN209.txl h r 4 (15 : Fin 24) = tab_txl_row4 h r 15 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_16 (h r : ℝ) : ZPN209.txl h r 4 (16 : Fin 24) = tab_txl_row4 h r 16 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_17 (h r : ℝ) : ZPN209.txl h r 4 (17 : Fin 24) = tab_txl_row4 h r 17 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_18 (h r : ℝ) : ZPN209.txl h r 4 (18 : Fin 24) = tab_txl_row4 h r 18 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_19 (h r : ℝ) : ZPN209.txl h r 4 (19 : Fin 24) = tab_txl_row4 h r 19 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_20 (h r : ℝ) : ZPN209.txl h r 4 (20 : Fin 24) = tab_txl_row4 h r 20 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_21 (h r : ℝ) : ZPN209.txl h r 4 (21 : Fin 24) = tab_txl_row4 h r 21 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_22 (h r : ℝ) : ZPN209.txl h r 4 (22 : Fin 24) = tab_txl_row4 h r 22 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4_col_23 (h r : ℝ) : ZPN209.txl h r 4 (23 : Fin 24) = tab_txl_row4 h r 23 := by
  simp only [ZPN209.txl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_4, ZPN209.ll_row_21]
  norm_num [tab_txl_row4, ZPN209.tab_tx, ZPN209.tab_tx_row4, ZPN209.tab_ll, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem txl_row_4 (h r : ℝ) (j : Fin 24) : ZPN209.txl h r 4 j = tab_txl_row4 h r j := by
  fin_cases j
  · exact txl_row_4_col_0 h r
  · exact txl_row_4_col_1 h r
  · exact txl_row_4_col_2 h r
  · exact txl_row_4_col_3 h r
  · exact txl_row_4_col_4 h r
  · exact txl_row_4_col_5 h r
  · exact txl_row_4_col_6 h r
  · exact txl_row_4_col_7 h r
  · exact txl_row_4_col_8 h r
  · exact txl_row_4_col_9 h r
  · exact txl_row_4_col_10 h r
  · exact txl_row_4_col_11 h r
  · exact txl_row_4_col_12 h r
  · exact txl_row_4_col_13 h r
  · exact txl_row_4_col_14 h r
  · exact txl_row_4_col_15 h r
  · exact txl_row_4_col_16 h r
  · exact txl_row_4_col_17 h r
  · exact txl_row_4_col_18 h r
  · exact txl_row_4_col_19 h r
  · exact txl_row_4_col_20 h r
  · exact txl_row_4_col_21 h r
  · exact txl_row_4_col_22 h r
  · exact txl_row_4_col_23 h r

theorem comtx_row_4_col_0 (h r : ℝ) : ZPN209.comtx h r 4 (0 : Fin 24) = tab_comtx_row4 h r 0 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_1 (h r : ℝ) : ZPN209.comtx h r 4 (1 : Fin 24) = tab_comtx_row4 h r 1 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_2 (h r : ℝ) : ZPN209.comtx h r 4 (2 : Fin 24) = tab_comtx_row4 h r 2 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_3 (h r : ℝ) : ZPN209.comtx h r 4 (3 : Fin 24) = tab_comtx_row4 h r 3 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_4 (h r : ℝ) : ZPN209.comtx h r 4 (4 : Fin 24) = tab_comtx_row4 h r 4 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_5 (h r : ℝ) : ZPN209.comtx h r 4 (5 : Fin 24) = tab_comtx_row4 h r 5 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_6 (h r : ℝ) : ZPN209.comtx h r 4 (6 : Fin 24) = tab_comtx_row4 h r 6 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_7 (h r : ℝ) : ZPN209.comtx h r 4 (7 : Fin 24) = tab_comtx_row4 h r 7 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_8 (h r : ℝ) : ZPN209.comtx h r 4 (8 : Fin 24) = tab_comtx_row4 h r 8 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_9 (h r : ℝ) : ZPN209.comtx h r 4 (9 : Fin 24) = tab_comtx_row4 h r 9 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_10 (h r : ℝ) : ZPN209.comtx h r 4 (10 : Fin 24) = tab_comtx_row4 h r 10 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_11 (h r : ℝ) : ZPN209.comtx h r 4 (11 : Fin 24) = tab_comtx_row4 h r 11 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_12 (h r : ℝ) : ZPN209.comtx h r 4 (12 : Fin 24) = tab_comtx_row4 h r 12 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_13 (h r : ℝ) : ZPN209.comtx h r 4 (13 : Fin 24) = tab_comtx_row4 h r 13 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_14 (h r : ℝ) : ZPN209.comtx h r 4 (14 : Fin 24) = tab_comtx_row4 h r 14 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_15 (h r : ℝ) : ZPN209.comtx h r 4 (15 : Fin 24) = tab_comtx_row4 h r 15 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_16 (h r : ℝ) : ZPN209.comtx h r 4 (16 : Fin 24) = tab_comtx_row4 h r 16 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_17 (h r : ℝ) : ZPN209.comtx h r 4 (17 : Fin 24) = tab_comtx_row4 h r 17 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_18 (h r : ℝ) : ZPN209.comtx h r 4 (18 : Fin 24) = tab_comtx_row4 h r 18 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_19 (h r : ℝ) : ZPN209.comtx h r 4 (19 : Fin 24) = tab_comtx_row4 h r 19 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_20 (h r : ℝ) : ZPN209.comtx h r 4 (20 : Fin 24) = tab_comtx_row4 h r 20 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_21 (h r : ℝ) : ZPN209.comtx h r 4 (21 : Fin 24) = tab_comtx_row4 h r 21 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_22 (h r : ℝ) : ZPN209.comtx h r 4 (22 : Fin 24) = tab_comtx_row4 h r 22 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4_col_23 (h r : ℝ) : ZPN209.comtx h r 4 (23 : Fin 24) = tab_comtx_row4 h r 23 := by
  simp only [ZPN209.comtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ltx_row_4, txl_row_4]
  norm_num [tab_comtx_row4, tab_ltx_row4, tab_txl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem comtx_row_4 (h r : ℝ) (j : Fin 24) : ZPN209.comtx h r 4 j = tab_comtx_row4 h r j := by
  fin_cases j
  · exact comtx_row_4_col_0 h r
  · exact comtx_row_4_col_1 h r
  · exact comtx_row_4_col_2 h r
  · exact comtx_row_4_col_3 h r
  · exact comtx_row_4_col_4 h r
  · exact comtx_row_4_col_5 h r
  · exact comtx_row_4_col_6 h r
  · exact comtx_row_4_col_7 h r
  · exact comtx_row_4_col_8 h r
  · exact comtx_row_4_col_9 h r
  · exact comtx_row_4_col_10 h r
  · exact comtx_row_4_col_11 h r
  · exact comtx_row_4_col_12 h r
  · exact comtx_row_4_col_13 h r
  · exact comtx_row_4_col_14 h r
  · exact comtx_row_4_col_15 h r
  · exact comtx_row_4_col_16 h r
  · exact comtx_row_4_col_17 h r
  · exact comtx_row_4_col_18 h r
  · exact comtx_row_4_col_19 h r
  · exact comtx_row_4_col_20 h r
  · exact comtx_row_4_col_21 h r
  · exact comtx_row_4_col_22 h r
  · exact comtx_row_4_col_23 h r

theorem yctx_row_10_col_0 (h r : ℝ) : ZPN209.yctx h r 10 (0 : Fin 24) = tab_yctx_row10 h r 0 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_1 (h r : ℝ) : ZPN209.yctx h r 10 (1 : Fin 24) = tab_yctx_row10 h r 1 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_2 (h r : ℝ) : ZPN209.yctx h r 10 (2 : Fin 24) = tab_yctx_row10 h r 2 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_3 (h r : ℝ) : ZPN209.yctx h r 10 (3 : Fin 24) = tab_yctx_row10 h r 3 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_4 (h r : ℝ) : ZPN209.yctx h r 10 (4 : Fin 24) = tab_yctx_row10 h r 4 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_5 (h r : ℝ) : ZPN209.yctx h r 10 (5 : Fin 24) = tab_yctx_row10 h r 5 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_6 (h r : ℝ) : ZPN209.yctx h r 10 (6 : Fin 24) = tab_yctx_row10 h r 6 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_7 (h r : ℝ) : ZPN209.yctx h r 10 (7 : Fin 24) = tab_yctx_row10 h r 7 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_8 (h r : ℝ) : ZPN209.yctx h r 10 (8 : Fin 24) = tab_yctx_row10 h r 8 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_9 (h r : ℝ) : ZPN209.yctx h r 10 (9 : Fin 24) = tab_yctx_row10 h r 9 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_10 (h r : ℝ) : ZPN209.yctx h r 10 (10 : Fin 24) = tab_yctx_row10 h r 10 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_11 (h r : ℝ) : ZPN209.yctx h r 10 (11 : Fin 24) = tab_yctx_row10 h r 11 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_12 (h r : ℝ) : ZPN209.yctx h r 10 (12 : Fin 24) = tab_yctx_row10 h r 12 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_13 (h r : ℝ) : ZPN209.yctx h r 10 (13 : Fin 24) = tab_yctx_row10 h r 13 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_14 (h r : ℝ) : ZPN209.yctx h r 10 (14 : Fin 24) = tab_yctx_row10 h r 14 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_15 (h r : ℝ) : ZPN209.yctx h r 10 (15 : Fin 24) = tab_yctx_row10 h r 15 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_16 (h r : ℝ) : ZPN209.yctx h r 10 (16 : Fin 24) = tab_yctx_row10 h r 16 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_17 (h r : ℝ) : ZPN209.yctx h r 10 (17 : Fin 24) = tab_yctx_row10 h r 17 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_18 (h r : ℝ) : ZPN209.yctx h r 10 (18 : Fin 24) = tab_yctx_row10 h r 18 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_19 (h r : ℝ) : ZPN209.yctx h r 10 (19 : Fin 24) = tab_yctx_row10 h r 19 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_20 (h r : ℝ) : ZPN209.yctx h r 10 (20 : Fin 24) = tab_yctx_row10 h r 20 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_21 (h r : ℝ) : ZPN209.yctx h r 10 (21 : Fin 24) = tab_yctx_row10 h r 21 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_22 (h r : ℝ) : ZPN209.yctx h r 10 (22 : Fin 24) = tab_yctx_row10 h r 22 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10_col_23 (h r : ℝ) : ZPN209.yctx h r 10 (23 : Fin 24) = tab_yctx_row10 h r 23 := by
  simp only [ZPN209.yctx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, comtx_row_4]
  norm_num [tab_yctx_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_comtx_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem yctx_row_10 (h r : ℝ) (j : Fin 24) : ZPN209.yctx h r 10 j = tab_yctx_row10 h r j := by
  fin_cases j
  · exact yctx_row_10_col_0 h r
  · exact yctx_row_10_col_1 h r
  · exact yctx_row_10_col_2 h r
  · exact yctx_row_10_col_3 h r
  · exact yctx_row_10_col_4 h r
  · exact yctx_row_10_col_5 h r
  · exact yctx_row_10_col_6 h r
  · exact yctx_row_10_col_7 h r
  · exact yctx_row_10_col_8 h r
  · exact yctx_row_10_col_9 h r
  · exact yctx_row_10_col_10 h r
  · exact yctx_row_10_col_11 h r
  · exact yctx_row_10_col_12 h r
  · exact yctx_row_10_col_13 h r
  · exact yctx_row_10_col_14 h r
  · exact yctx_row_10_col_15 h r
  · exact yctx_row_10_col_16 h r
  · exact yctx_row_10_col_17 h r
  · exact yctx_row_10_col_18 h r
  · exact yctx_row_10_col_19 h r
  · exact yctx_row_10_col_20 h r
  · exact yctx_row_10_col_21 h r
  · exact yctx_row_10_col_22 h r
  · exact yctx_row_10_col_23 h r

theorem lbc_row_4_col_0 (h r : ℝ) : ZPN209.lbc h r 4 (0 : Fin 24) = tab_lbc_row4 h r 0 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_1 (h r : ℝ) : ZPN209.lbc h r 4 (1 : Fin 24) = tab_lbc_row4 h r 1 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_2 (h r : ℝ) : ZPN209.lbc h r 4 (2 : Fin 24) = tab_lbc_row4 h r 2 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_3 (h r : ℝ) : ZPN209.lbc h r 4 (3 : Fin 24) = tab_lbc_row4 h r 3 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_4 (h r : ℝ) : ZPN209.lbc h r 4 (4 : Fin 24) = tab_lbc_row4 h r 4 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_5 (h r : ℝ) : ZPN209.lbc h r 4 (5 : Fin 24) = tab_lbc_row4 h r 5 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_6 (h r : ℝ) : ZPN209.lbc h r 4 (6 : Fin 24) = tab_lbc_row4 h r 6 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_7 (h r : ℝ) : ZPN209.lbc h r 4 (7 : Fin 24) = tab_lbc_row4 h r 7 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_8 (h r : ℝ) : ZPN209.lbc h r 4 (8 : Fin 24) = tab_lbc_row4 h r 8 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_9 (h r : ℝ) : ZPN209.lbc h r 4 (9 : Fin 24) = tab_lbc_row4 h r 9 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_10 (h r : ℝ) : ZPN209.lbc h r 4 (10 : Fin 24) = tab_lbc_row4 h r 10 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_11 (h r : ℝ) : ZPN209.lbc h r 4 (11 : Fin 24) = tab_lbc_row4 h r 11 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_12 (h r : ℝ) : ZPN209.lbc h r 4 (12 : Fin 24) = tab_lbc_row4 h r 12 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_13 (h r : ℝ) : ZPN209.lbc h r 4 (13 : Fin 24) = tab_lbc_row4 h r 13 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_14 (h r : ℝ) : ZPN209.lbc h r 4 (14 : Fin 24) = tab_lbc_row4 h r 14 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_15 (h r : ℝ) : ZPN209.lbc h r 4 (15 : Fin 24) = tab_lbc_row4 h r 15 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_16 (h r : ℝ) : ZPN209.lbc h r 4 (16 : Fin 24) = tab_lbc_row4 h r 16 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_17 (h r : ℝ) : ZPN209.lbc h r 4 (17 : Fin 24) = tab_lbc_row4 h r 17 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_18 (h r : ℝ) : ZPN209.lbc h r 4 (18 : Fin 24) = tab_lbc_row4 h r 18 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_19 (h r : ℝ) : ZPN209.lbc h r 4 (19 : Fin 24) = tab_lbc_row4 h r 19 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_20 (h r : ℝ) : ZPN209.lbc h r 4 (20 : Fin 24) = tab_lbc_row4 h r 20 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_21 (h r : ℝ) : ZPN209.lbc h r 4 (21 : Fin 24) = tab_lbc_row4 h r 21 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_22 (h r : ℝ) : ZPN209.lbc h r 4 (22 : Fin 24) = tab_lbc_row4 h r 22 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4_col_23 (h r : ℝ) : ZPN209.lbc h r 4 (23 : Fin 24) = tab_lbc_row4 h r 23 := by
  simp only [ZPN209.lbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.ll_row_4, ZPN209.bc_row_5]
  norm_num [tab_lbc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row4, ZPN209.tab_bc, ZPN209.tab_bc_row5, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem lbc_row_4 (h r : ℝ) (j : Fin 24) : ZPN209.lbc h r 4 j = tab_lbc_row4 h r j := by
  fin_cases j
  · exact lbc_row_4_col_0 h r
  · exact lbc_row_4_col_1 h r
  · exact lbc_row_4_col_2 h r
  · exact lbc_row_4_col_3 h r
  · exact lbc_row_4_col_4 h r
  · exact lbc_row_4_col_5 h r
  · exact lbc_row_4_col_6 h r
  · exact lbc_row_4_col_7 h r
  · exact lbc_row_4_col_8 h r
  · exact lbc_row_4_col_9 h r
  · exact lbc_row_4_col_10 h r
  · exact lbc_row_4_col_11 h r
  · exact lbc_row_4_col_12 h r
  · exact lbc_row_4_col_13 h r
  · exact lbc_row_4_col_14 h r
  · exact lbc_row_4_col_15 h r
  · exact lbc_row_4_col_16 h r
  · exact lbc_row_4_col_17 h r
  · exact lbc_row_4_col_18 h r
  · exact lbc_row_4_col_19 h r
  · exact lbc_row_4_col_20 h r
  · exact lbc_row_4_col_21 h r
  · exact lbc_row_4_col_22 h r
  · exact lbc_row_4_col_23 h r

theorem bcl_row_4_col_0 (h r : ℝ) : ZPN209.bcl h r 4 (0 : Fin 24) = tab_bcl_row4 h r 0 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_1 (h r : ℝ) : ZPN209.bcl h r 4 (1 : Fin 24) = tab_bcl_row4 h r 1 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_2 (h r : ℝ) : ZPN209.bcl h r 4 (2 : Fin 24) = tab_bcl_row4 h r 2 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_3 (h r : ℝ) : ZPN209.bcl h r 4 (3 : Fin 24) = tab_bcl_row4 h r 3 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_4 (h r : ℝ) : ZPN209.bcl h r 4 (4 : Fin 24) = tab_bcl_row4 h r 4 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_5 (h r : ℝ) : ZPN209.bcl h r 4 (5 : Fin 24) = tab_bcl_row4 h r 5 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_6 (h r : ℝ) : ZPN209.bcl h r 4 (6 : Fin 24) = tab_bcl_row4 h r 6 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_7 (h r : ℝ) : ZPN209.bcl h r 4 (7 : Fin 24) = tab_bcl_row4 h r 7 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_8 (h r : ℝ) : ZPN209.bcl h r 4 (8 : Fin 24) = tab_bcl_row4 h r 8 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_9 (h r : ℝ) : ZPN209.bcl h r 4 (9 : Fin 24) = tab_bcl_row4 h r 9 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_10 (h r : ℝ) : ZPN209.bcl h r 4 (10 : Fin 24) = tab_bcl_row4 h r 10 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_11 (h r : ℝ) : ZPN209.bcl h r 4 (11 : Fin 24) = tab_bcl_row4 h r 11 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_12 (h r : ℝ) : ZPN209.bcl h r 4 (12 : Fin 24) = tab_bcl_row4 h r 12 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_13 (h r : ℝ) : ZPN209.bcl h r 4 (13 : Fin 24) = tab_bcl_row4 h r 13 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_14 (h r : ℝ) : ZPN209.bcl h r 4 (14 : Fin 24) = tab_bcl_row4 h r 14 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_15 (h r : ℝ) : ZPN209.bcl h r 4 (15 : Fin 24) = tab_bcl_row4 h r 15 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_16 (h r : ℝ) : ZPN209.bcl h r 4 (16 : Fin 24) = tab_bcl_row4 h r 16 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_17 (h r : ℝ) : ZPN209.bcl h r 4 (17 : Fin 24) = tab_bcl_row4 h r 17 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_18 (h r : ℝ) : ZPN209.bcl h r 4 (18 : Fin 24) = tab_bcl_row4 h r 18 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_19 (h r : ℝ) : ZPN209.bcl h r 4 (19 : Fin 24) = tab_bcl_row4 h r 19 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_20 (h r : ℝ) : ZPN209.bcl h r 4 (20 : Fin 24) = tab_bcl_row4 h r 20 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_21 (h r : ℝ) : ZPN209.bcl h r 4 (21 : Fin 24) = tab_bcl_row4 h r 21 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_22 (h r : ℝ) : ZPN209.bcl h r 4 (22 : Fin 24) = tab_bcl_row4 h r 22 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4_col_23 (h r : ℝ) : ZPN209.bcl h r 4 (23 : Fin 24) = tab_bcl_row4 h r 23 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_4, ZPN209.ll_row_2, ZPN209.ll_row_21]
  norm_num [tab_bcl_row4, ZPN209.tab_bc, ZPN209.tab_bc_row4, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll_row21, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcl_row_4 (h r : ℝ) (j : Fin 24) : ZPN209.bcl h r 4 j = tab_bcl_row4 h r j := by
  fin_cases j
  · exact bcl_row_4_col_0 h r
  · exact bcl_row_4_col_1 h r
  · exact bcl_row_4_col_2 h r
  · exact bcl_row_4_col_3 h r
  · exact bcl_row_4_col_4 h r
  · exact bcl_row_4_col_5 h r
  · exact bcl_row_4_col_6 h r
  · exact bcl_row_4_col_7 h r
  · exact bcl_row_4_col_8 h r
  · exact bcl_row_4_col_9 h r
  · exact bcl_row_4_col_10 h r
  · exact bcl_row_4_col_11 h r
  · exact bcl_row_4_col_12 h r
  · exact bcl_row_4_col_13 h r
  · exact bcl_row_4_col_14 h r
  · exact bcl_row_4_col_15 h r
  · exact bcl_row_4_col_16 h r
  · exact bcl_row_4_col_17 h r
  · exact bcl_row_4_col_18 h r
  · exact bcl_row_4_col_19 h r
  · exact bcl_row_4_col_20 h r
  · exact bcl_row_4_col_21 h r
  · exact bcl_row_4_col_22 h r
  · exact bcl_row_4_col_23 h r

theorem combc_row_4_col_0 (h r : ℝ) : ZPN209.combc h r 4 (0 : Fin 24) = tab_combc_row4 h r 0 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_1 (h r : ℝ) : ZPN209.combc h r 4 (1 : Fin 24) = tab_combc_row4 h r 1 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_2 (h r : ℝ) : ZPN209.combc h r 4 (2 : Fin 24) = tab_combc_row4 h r 2 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_3 (h r : ℝ) : ZPN209.combc h r 4 (3 : Fin 24) = tab_combc_row4 h r 3 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_4 (h r : ℝ) : ZPN209.combc h r 4 (4 : Fin 24) = tab_combc_row4 h r 4 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_5 (h r : ℝ) : ZPN209.combc h r 4 (5 : Fin 24) = tab_combc_row4 h r 5 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_6 (h r : ℝ) : ZPN209.combc h r 4 (6 : Fin 24) = tab_combc_row4 h r 6 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_7 (h r : ℝ) : ZPN209.combc h r 4 (7 : Fin 24) = tab_combc_row4 h r 7 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_8 (h r : ℝ) : ZPN209.combc h r 4 (8 : Fin 24) = tab_combc_row4 h r 8 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_9 (h r : ℝ) : ZPN209.combc h r 4 (9 : Fin 24) = tab_combc_row4 h r 9 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_10 (h r : ℝ) : ZPN209.combc h r 4 (10 : Fin 24) = tab_combc_row4 h r 10 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_11 (h r : ℝ) : ZPN209.combc h r 4 (11 : Fin 24) = tab_combc_row4 h r 11 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_12 (h r : ℝ) : ZPN209.combc h r 4 (12 : Fin 24) = tab_combc_row4 h r 12 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_13 (h r : ℝ) : ZPN209.combc h r 4 (13 : Fin 24) = tab_combc_row4 h r 13 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_14 (h r : ℝ) : ZPN209.combc h r 4 (14 : Fin 24) = tab_combc_row4 h r 14 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_15 (h r : ℝ) : ZPN209.combc h r 4 (15 : Fin 24) = tab_combc_row4 h r 15 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_16 (h r : ℝ) : ZPN209.combc h r 4 (16 : Fin 24) = tab_combc_row4 h r 16 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_17 (h r : ℝ) : ZPN209.combc h r 4 (17 : Fin 24) = tab_combc_row4 h r 17 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_18 (h r : ℝ) : ZPN209.combc h r 4 (18 : Fin 24) = tab_combc_row4 h r 18 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_19 (h r : ℝ) : ZPN209.combc h r 4 (19 : Fin 24) = tab_combc_row4 h r 19 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_20 (h r : ℝ) : ZPN209.combc h r 4 (20 : Fin 24) = tab_combc_row4 h r 20 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_21 (h r : ℝ) : ZPN209.combc h r 4 (21 : Fin 24) = tab_combc_row4 h r 21 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_22 (h r : ℝ) : ZPN209.combc h r 4 (22 : Fin 24) = tab_combc_row4 h r 22 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4_col_23 (h r : ℝ) : ZPN209.combc h r 4 (23 : Fin 24) = tab_combc_row4 h r 23 := by
  simp only [ZPN209.combc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, lbc_row_4, bcl_row_4]
  norm_num [tab_combc_row4, tab_lbc_row4, tab_bcl_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem combc_row_4 (h r : ℝ) (j : Fin 24) : ZPN209.combc h r 4 j = tab_combc_row4 h r j := by
  fin_cases j
  · exact combc_row_4_col_0 h r
  · exact combc_row_4_col_1 h r
  · exact combc_row_4_col_2 h r
  · exact combc_row_4_col_3 h r
  · exact combc_row_4_col_4 h r
  · exact combc_row_4_col_5 h r
  · exact combc_row_4_col_6 h r
  · exact combc_row_4_col_7 h r
  · exact combc_row_4_col_8 h r
  · exact combc_row_4_col_9 h r
  · exact combc_row_4_col_10 h r
  · exact combc_row_4_col_11 h r
  · exact combc_row_4_col_12 h r
  · exact combc_row_4_col_13 h r
  · exact combc_row_4_col_14 h r
  · exact combc_row_4_col_15 h r
  · exact combc_row_4_col_16 h r
  · exact combc_row_4_col_17 h r
  · exact combc_row_4_col_18 h r
  · exact combc_row_4_col_19 h r
  · exact combc_row_4_col_20 h r
  · exact combc_row_4_col_21 h r
  · exact combc_row_4_col_22 h r
  · exact combc_row_4_col_23 h r

theorem ycbc_row_10_col_0 (h r : ℝ) : ZPN209.ycbc h r 10 (0 : Fin 24) = tab_ycbc_row10 h r 0 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_1 (h r : ℝ) : ZPN209.ycbc h r 10 (1 : Fin 24) = tab_ycbc_row10 h r 1 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_2 (h r : ℝ) : ZPN209.ycbc h r 10 (2 : Fin 24) = tab_ycbc_row10 h r 2 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_3 (h r : ℝ) : ZPN209.ycbc h r 10 (3 : Fin 24) = tab_ycbc_row10 h r 3 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_4 (h r : ℝ) : ZPN209.ycbc h r 10 (4 : Fin 24) = tab_ycbc_row10 h r 4 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_5 (h r : ℝ) : ZPN209.ycbc h r 10 (5 : Fin 24) = tab_ycbc_row10 h r 5 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_6 (h r : ℝ) : ZPN209.ycbc h r 10 (6 : Fin 24) = tab_ycbc_row10 h r 6 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_7 (h r : ℝ) : ZPN209.ycbc h r 10 (7 : Fin 24) = tab_ycbc_row10 h r 7 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_8 (h r : ℝ) : ZPN209.ycbc h r 10 (8 : Fin 24) = tab_ycbc_row10 h r 8 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_9 (h r : ℝ) : ZPN209.ycbc h r 10 (9 : Fin 24) = tab_ycbc_row10 h r 9 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_10 (h r : ℝ) : ZPN209.ycbc h r 10 (10 : Fin 24) = tab_ycbc_row10 h r 10 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_11 (h r : ℝ) : ZPN209.ycbc h r 10 (11 : Fin 24) = tab_ycbc_row10 h r 11 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_12 (h r : ℝ) : ZPN209.ycbc h r 10 (12 : Fin 24) = tab_ycbc_row10 h r 12 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_13 (h r : ℝ) : ZPN209.ycbc h r 10 (13 : Fin 24) = tab_ycbc_row10 h r 13 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_14 (h r : ℝ) : ZPN209.ycbc h r 10 (14 : Fin 24) = tab_ycbc_row10 h r 14 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_15 (h r : ℝ) : ZPN209.ycbc h r 10 (15 : Fin 24) = tab_ycbc_row10 h r 15 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_16 (h r : ℝ) : ZPN209.ycbc h r 10 (16 : Fin 24) = tab_ycbc_row10 h r 16 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_17 (h r : ℝ) : ZPN209.ycbc h r 10 (17 : Fin 24) = tab_ycbc_row10 h r 17 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_18 (h r : ℝ) : ZPN209.ycbc h r 10 (18 : Fin 24) = tab_ycbc_row10 h r 18 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_19 (h r : ℝ) : ZPN209.ycbc h r 10 (19 : Fin 24) = tab_ycbc_row10 h r 19 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_20 (h r : ℝ) : ZPN209.ycbc h r 10 (20 : Fin 24) = tab_ycbc_row10 h r 20 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_21 (h r : ℝ) : ZPN209.ycbc h r 10 (21 : Fin 24) = tab_ycbc_row10 h r 21 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_22 (h r : ℝ) : ZPN209.ycbc h r 10 (22 : Fin 24) = tab_ycbc_row10 h r 22 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10_col_23 (h r : ℝ) : ZPN209.ycbc h r 10 (23 : Fin 24) = tab_ycbc_row10 h r 23 := by
  simp only [ZPN209.ycbc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_10, combc_row_4]
  norm_num [tab_ycbc_row10, ZPN209.tab_yy, ZPN209.tab_yy_row10, tab_combc_row4, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem ycbc_row_10 (h r : ℝ) (j : Fin 24) : ZPN209.ycbc h r 10 j = tab_ycbc_row10 h r j := by
  fin_cases j
  · exact ycbc_row_10_col_0 h r
  · exact ycbc_row_10_col_1 h r
  · exact ycbc_row_10_col_2 h r
  · exact ycbc_row_10_col_3 h r
  · exact ycbc_row_10_col_4 h r
  · exact ycbc_row_10_col_5 h r
  · exact ycbc_row_10_col_6 h r
  · exact ycbc_row_10_col_7 h r
  · exact ycbc_row_10_col_8 h r
  · exact ycbc_row_10_col_9 h r
  · exact ycbc_row_10_col_10 h r
  · exact ycbc_row_10_col_11 h r
  · exact ycbc_row_10_col_12 h r
  · exact ycbc_row_10_col_13 h r
  · exact ycbc_row_10_col_14 h r
  · exact ycbc_row_10_col_15 h r
  · exact ycbc_row_10_col_16 h r
  · exact ycbc_row_10_col_17 h r
  · exact ycbc_row_10_col_18 h r
  · exact ycbc_row_10_col_19 h r
  · exact ycbc_row_10_col_20 h r
  · exact ycbc_row_10_col_21 h r
  · exact ycbc_row_10_col_22 h r
  · exact ycbc_row_10_col_23 h r

theorem bc_row_15_col_0 (h r : ℝ) : ZPN209.bc h r 15 (0 : Fin 24) = tab_bc_row15 h r 0 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_1 (h r : ℝ) : ZPN209.bc h r 15 (1 : Fin 24) = tab_bc_row15 h r 1 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_2 (h r : ℝ) : ZPN209.bc h r 15 (2 : Fin 24) = tab_bc_row15 h r 2 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_3 (h r : ℝ) : ZPN209.bc h r 15 (3 : Fin 24) = tab_bc_row15 h r 3 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_4 (h r : ℝ) : ZPN209.bc h r 15 (4 : Fin 24) = tab_bc_row15 h r 4 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_5 (h r : ℝ) : ZPN209.bc h r 15 (5 : Fin 24) = tab_bc_row15 h r 5 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_6 (h r : ℝ) : ZPN209.bc h r 15 (6 : Fin 24) = tab_bc_row15 h r 6 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_7 (h r : ℝ) : ZPN209.bc h r 15 (7 : Fin 24) = tab_bc_row15 h r 7 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_8 (h r : ℝ) : ZPN209.bc h r 15 (8 : Fin 24) = tab_bc_row15 h r 8 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_9 (h r : ℝ) : ZPN209.bc h r 15 (9 : Fin 24) = tab_bc_row15 h r 9 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_10 (h r : ℝ) : ZPN209.bc h r 15 (10 : Fin 24) = tab_bc_row15 h r 10 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_11 (h r : ℝ) : ZPN209.bc h r 15 (11 : Fin 24) = tab_bc_row15 h r 11 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_12 (h r : ℝ) : ZPN209.bc h r 15 (12 : Fin 24) = tab_bc_row15 h r 12 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_13 (h r : ℝ) : ZPN209.bc h r 15 (13 : Fin 24) = tab_bc_row15 h r 13 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_14 (h r : ℝ) : ZPN209.bc h r 15 (14 : Fin 24) = tab_bc_row15 h r 14 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_15 (h r : ℝ) : ZPN209.bc h r 15 (15 : Fin 24) = tab_bc_row15 h r 15 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_16 (h r : ℝ) : ZPN209.bc h r 15 (16 : Fin 24) = tab_bc_row15 h r 16 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_17 (h r : ℝ) : ZPN209.bc h r 15 (17 : Fin 24) = tab_bc_row15 h r 17 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_18 (h r : ℝ) : ZPN209.bc h r 15 (18 : Fin 24) = tab_bc_row15 h r 18 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_19 (h r : ℝ) : ZPN209.bc h r 15 (19 : Fin 24) = tab_bc_row15 h r 19 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_20 (h r : ℝ) : ZPN209.bc h r 15 (20 : Fin 24) = tab_bc_row15 h r 20 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_21 (h r : ℝ) : ZPN209.bc h r 15 (21 : Fin 24) = tab_bc_row15 h r 21 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_22 (h r : ℝ) : ZPN209.bc h r 15 (22 : Fin 24) = tab_bc_row15 h r 22 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15_col_23 (h r : ℝ) : ZPN209.bc h r 15 (23 : Fin 24) = tab_bc_row15 h r 23 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [tab_bc_row15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bc_row_15 (h r : ℝ) (j : Fin 24) : ZPN209.bc h r 15 j = tab_bc_row15 h r j := by
  fin_cases j
  · exact bc_row_15_col_0 h r
  · exact bc_row_15_col_1 h r
  · exact bc_row_15_col_2 h r
  · exact bc_row_15_col_3 h r
  · exact bc_row_15_col_4 h r
  · exact bc_row_15_col_5 h r
  · exact bc_row_15_col_6 h r
  · exact bc_row_15_col_7 h r
  · exact bc_row_15_col_8 h r
  · exact bc_row_15_col_9 h r
  · exact bc_row_15_col_10 h r
  · exact bc_row_15_col_11 h r
  · exact bc_row_15_col_12 h r
  · exact bc_row_15_col_13 h r
  · exact bc_row_15_col_14 h r
  · exact bc_row_15_col_15 h r
  · exact bc_row_15_col_16 h r
  · exact bc_row_15_col_17 h r
  · exact bc_row_15_col_18 h r
  · exact bc_row_15_col_19 h r
  · exact bc_row_15_col_20 h r
  · exact bc_row_15_col_21 h r
  · exact bc_row_15_col_22 h r
  · exact bc_row_15_col_23 h r

theorem bcsq_row_10_col_0 (h r : ℝ) : ZPN209.bcsq h r 10 (0 : Fin 24) = tab_bcsq_row10 h r 0 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_1 (h r : ℝ) : ZPN209.bcsq h r 10 (1 : Fin 24) = tab_bcsq_row10 h r 1 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_2 (h r : ℝ) : ZPN209.bcsq h r 10 (2 : Fin 24) = tab_bcsq_row10 h r 2 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_3 (h r : ℝ) : ZPN209.bcsq h r 10 (3 : Fin 24) = tab_bcsq_row10 h r 3 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_4 (h r : ℝ) : ZPN209.bcsq h r 10 (4 : Fin 24) = tab_bcsq_row10 h r 4 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_5 (h r : ℝ) : ZPN209.bcsq h r 10 (5 : Fin 24) = tab_bcsq_row10 h r 5 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_6 (h r : ℝ) : ZPN209.bcsq h r 10 (6 : Fin 24) = tab_bcsq_row10 h r 6 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_7 (h r : ℝ) : ZPN209.bcsq h r 10 (7 : Fin 24) = tab_bcsq_row10 h r 7 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_8 (h r : ℝ) : ZPN209.bcsq h r 10 (8 : Fin 24) = tab_bcsq_row10 h r 8 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_9 (h r : ℝ) : ZPN209.bcsq h r 10 (9 : Fin 24) = tab_bcsq_row10 h r 9 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_10 (h r : ℝ) : ZPN209.bcsq h r 10 (10 : Fin 24) = tab_bcsq_row10 h r 10 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_11 (h r : ℝ) : ZPN209.bcsq h r 10 (11 : Fin 24) = tab_bcsq_row10 h r 11 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_12 (h r : ℝ) : ZPN209.bcsq h r 10 (12 : Fin 24) = tab_bcsq_row10 h r 12 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_13 (h r : ℝ) : ZPN209.bcsq h r 10 (13 : Fin 24) = tab_bcsq_row10 h r 13 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_14 (h r : ℝ) : ZPN209.bcsq h r 10 (14 : Fin 24) = tab_bcsq_row10 h r 14 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_15 (h r : ℝ) : ZPN209.bcsq h r 10 (15 : Fin 24) = tab_bcsq_row10 h r 15 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_16 (h r : ℝ) : ZPN209.bcsq h r 10 (16 : Fin 24) = tab_bcsq_row10 h r 16 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_17 (h r : ℝ) : ZPN209.bcsq h r 10 (17 : Fin 24) = tab_bcsq_row10 h r 17 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_18 (h r : ℝ) : ZPN209.bcsq h r 10 (18 : Fin 24) = tab_bcsq_row10 h r 18 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_19 (h r : ℝ) : ZPN209.bcsq h r 10 (19 : Fin 24) = tab_bcsq_row10 h r 19 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_20 (h r : ℝ) : ZPN209.bcsq h r 10 (20 : Fin 24) = tab_bcsq_row10 h r 20 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_21 (h r : ℝ) : ZPN209.bcsq h r 10 (21 : Fin 24) = tab_bcsq_row10 h r 21 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_22 (h r : ℝ) : ZPN209.bcsq h r 10 (22 : Fin 24) = tab_bcsq_row10 h r 22 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10_col_23 (h r : ℝ) : ZPN209.bcsq h r 10 (23 : Fin 24) = tab_bcsq_row10 h r 23 := by
  simp only [ZPN209.bcsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_10, bc_row_15, ZPN209.bc_row_20]
  norm_num [tab_bcsq_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, tab_bc_row15, ZPN209.tab_bc_row20, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem bcsq_row_10 (h r : ℝ) (j : Fin 24) : ZPN209.bcsq h r 10 j = tab_bcsq_row10 h r j := by
  fin_cases j
  · exact bcsq_row_10_col_0 h r
  · exact bcsq_row_10_col_1 h r
  · exact bcsq_row_10_col_2 h r
  · exact bcsq_row_10_col_3 h r
  · exact bcsq_row_10_col_4 h r
  · exact bcsq_row_10_col_5 h r
  · exact bcsq_row_10_col_6 h r
  · exact bcsq_row_10_col_7 h r
  · exact bcsq_row_10_col_8 h r
  · exact bcsq_row_10_col_9 h r
  · exact bcsq_row_10_col_10 h r
  · exact bcsq_row_10_col_11 h r
  · exact bcsq_row_10_col_12 h r
  · exact bcsq_row_10_col_13 h r
  · exact bcsq_row_10_col_14 h r
  · exact bcsq_row_10_col_15 h r
  · exact bcsq_row_10_col_16 h r
  · exact bcsq_row_10_col_17 h r
  · exact bcsq_row_10_col_18 h r
  · exact bcsq_row_10_col_19 h r
  · exact bcsq_row_10_col_20 h r
  · exact bcsq_row_10_col_21 h r
  · exact bcsq_row_10_col_22 h r
  · exact bcsq_row_10_col_23 h r

theorem nn_row_10_col_0 (h r : ℝ) : ZPN209.nn h r 10 (0 : Fin 24) = tab_nn_row10 h r 0 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_1 (h r : ℝ) : ZPN209.nn h r 10 (1 : Fin 24) = tab_nn_row10 h r 1 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_2 (h r : ℝ) : ZPN209.nn h r 10 (2 : Fin 24) = tab_nn_row10 h r 2 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_3 (h r : ℝ) : ZPN209.nn h r 10 (3 : Fin 24) = tab_nn_row10 h r 3 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_4 (h r : ℝ) : ZPN209.nn h r 10 (4 : Fin 24) = tab_nn_row10 h r 4 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_5 (h r : ℝ) : ZPN209.nn h r 10 (5 : Fin 24) = tab_nn_row10 h r 5 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_6 (h r : ℝ) : ZPN209.nn h r 10 (6 : Fin 24) = tab_nn_row10 h r 6 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_7 (h r : ℝ) : ZPN209.nn h r 10 (7 : Fin 24) = tab_nn_row10 h r 7 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_8 (h r : ℝ) : ZPN209.nn h r 10 (8 : Fin 24) = tab_nn_row10 h r 8 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_9 (h r : ℝ) : ZPN209.nn h r 10 (9 : Fin 24) = tab_nn_row10 h r 9 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_10 (h r : ℝ) : ZPN209.nn h r 10 (10 : Fin 24) = tab_nn_row10 h r 10 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_11 (h r : ℝ) : ZPN209.nn h r 10 (11 : Fin 24) = tab_nn_row10 h r 11 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_12 (h r : ℝ) : ZPN209.nn h r 10 (12 : Fin 24) = tab_nn_row10 h r 12 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_13 (h r : ℝ) : ZPN209.nn h r 10 (13 : Fin 24) = tab_nn_row10 h r 13 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_14 (h r : ℝ) : ZPN209.nn h r 10 (14 : Fin 24) = tab_nn_row10 h r 14 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_15 (h r : ℝ) : ZPN209.nn h r 10 (15 : Fin 24) = tab_nn_row10 h r 15 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_16 (h r : ℝ) : ZPN209.nn h r 10 (16 : Fin 24) = tab_nn_row10 h r 16 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_17 (h r : ℝ) : ZPN209.nn h r 10 (17 : Fin 24) = tab_nn_row10 h r 17 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_18 (h r : ℝ) : ZPN209.nn h r 10 (18 : Fin 24) = tab_nn_row10 h r 18 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_19 (h r : ℝ) : ZPN209.nn h r 10 (19 : Fin 24) = tab_nn_row10 h r 19 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_20 (h r : ℝ) : ZPN209.nn h r 10 (20 : Fin 24) = tab_nn_row10 h r 20 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_21 (h r : ℝ) : ZPN209.nn h r 10 (21 : Fin 24) = tab_nn_row10 h r 21 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_22 (h r : ℝ) : ZPN209.nn h r 10 (22 : Fin 24) = tab_nn_row10 h r 22 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10_col_23 (h r : ℝ) : ZPN209.nn h r 10 (23 : Fin 24) = tab_nn_row10 h r 23 := by
  simp only [ZPN209.nn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tt_row_10, ZPN209.bc_row_10, ZPN209.yl_row_10, xyl_row_10, xtx_row_10, xtt_row_10, xbc_row_10, yctx_row_10, ycbc_row_10, bcsq_row_10]
  norm_num [tab_nn_row10, ZPN209.tab_tt, ZPN209.tab_tt_row10, ZPN209.tab_bc, ZPN209.tab_bc_row10, ZPN209.tab_yl, ZPN209.tab_yl_row10, tab_xyl_row10, tab_xtx_row10, tab_xtt_row10, tab_xbc_row10, tab_yctx_row10, tab_ycbc_row10, tab_bcsq_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem nn_row_10 (h r : ℝ) (j : Fin 24) : ZPN209.nn h r 10 j = tab_nn_row10 h r j := by
  fin_cases j
  · exact nn_row_10_col_0 h r
  · exact nn_row_10_col_1 h r
  · exact nn_row_10_col_2 h r
  · exact nn_row_10_col_3 h r
  · exact nn_row_10_col_4 h r
  · exact nn_row_10_col_5 h r
  · exact nn_row_10_col_6 h r
  · exact nn_row_10_col_7 h r
  · exact nn_row_10_col_8 h r
  · exact nn_row_10_col_9 h r
  · exact nn_row_10_col_10 h r
  · exact nn_row_10_col_11 h r
  · exact nn_row_10_col_12 h r
  · exact nn_row_10_col_13 h r
  · exact nn_row_10_col_14 h r
  · exact nn_row_10_col_15 h r
  · exact nn_row_10_col_16 h r
  · exact nn_row_10_col_17 h r
  · exact nn_row_10_col_18 h r
  · exact nn_row_10_col_19 h r
  · exact nn_row_10_col_20 h r
  · exact nn_row_10_col_21 h r
  · exact nn_row_10_col_22 h r
  · exact nn_row_10_col_23 h r

theorem dd_row_10_col_0 (h r : ℝ) : ZPN209.dd h r 10 (0 : Fin 24) = tab_dd_row10 h r 0 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_1 (h r : ℝ) : ZPN209.dd h r 10 (1 : Fin 24) = tab_dd_row10 h r 1 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_2 (h r : ℝ) : ZPN209.dd h r 10 (2 : Fin 24) = tab_dd_row10 h r 2 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_3 (h r : ℝ) : ZPN209.dd h r 10 (3 : Fin 24) = tab_dd_row10 h r 3 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_4 (h r : ℝ) : ZPN209.dd h r 10 (4 : Fin 24) = tab_dd_row10 h r 4 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_5 (h r : ℝ) : ZPN209.dd h r 10 (5 : Fin 24) = tab_dd_row10 h r 5 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_6 (h r : ℝ) : ZPN209.dd h r 10 (6 : Fin 24) = tab_dd_row10 h r 6 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_7 (h r : ℝ) : ZPN209.dd h r 10 (7 : Fin 24) = tab_dd_row10 h r 7 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_8 (h r : ℝ) : ZPN209.dd h r 10 (8 : Fin 24) = tab_dd_row10 h r 8 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_9 (h r : ℝ) : ZPN209.dd h r 10 (9 : Fin 24) = tab_dd_row10 h r 9 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_10 (h r : ℝ) : ZPN209.dd h r 10 (10 : Fin 24) = tab_dd_row10 h r 10 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_11 (h r : ℝ) : ZPN209.dd h r 10 (11 : Fin 24) = tab_dd_row10 h r 11 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_12 (h r : ℝ) : ZPN209.dd h r 10 (12 : Fin 24) = tab_dd_row10 h r 12 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_13 (h r : ℝ) : ZPN209.dd h r 10 (13 : Fin 24) = tab_dd_row10 h r 13 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_14 (h r : ℝ) : ZPN209.dd h r 10 (14 : Fin 24) = tab_dd_row10 h r 14 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_15 (h r : ℝ) : ZPN209.dd h r 10 (15 : Fin 24) = tab_dd_row10 h r 15 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_16 (h r : ℝ) : ZPN209.dd h r 10 (16 : Fin 24) = tab_dd_row10 h r 16 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_17 (h r : ℝ) : ZPN209.dd h r 10 (17 : Fin 24) = tab_dd_row10 h r 17 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_18 (h r : ℝ) : ZPN209.dd h r 10 (18 : Fin 24) = tab_dd_row10 h r 18 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_19 (h r : ℝ) : ZPN209.dd h r 10 (19 : Fin 24) = tab_dd_row10 h r 19 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_20 (h r : ℝ) : ZPN209.dd h r 10 (20 : Fin 24) = tab_dd_row10 h r 20 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_21 (h r : ℝ) : ZPN209.dd h r 10 (21 : Fin 24) = tab_dd_row10 h r 21 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_22 (h r : ℝ) : ZPN209.dd h r 10 (22 : Fin 24) = tab_dd_row10 h r 22 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10_col_23 (h r : ℝ) : ZPN209.dd h r 10 (23 : Fin 24) = tab_dd_row10 h r 23 := by
  simp only [ZPN209.dd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, gram_row_10, jj_row_10, hsq_row_10, nn_row_10]
  norm_num [tab_dd_row10, tab_gram_row10, tab_jj_row10, tab_hsq_row10, tab_nn_row10, p, q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem dd_row_10 (h r : ℝ) (j : Fin 24) : ZPN209.dd h r 10 j = tab_dd_row10 h r j := by
  fin_cases j
  · exact dd_row_10_col_0 h r
  · exact dd_row_10_col_1 h r
  · exact dd_row_10_col_2 h r
  · exact dd_row_10_col_3 h r
  · exact dd_row_10_col_4 h r
  · exact dd_row_10_col_5 h r
  · exact dd_row_10_col_6 h r
  · exact dd_row_10_col_7 h r
  · exact dd_row_10_col_8 h r
  · exact dd_row_10_col_9 h r
  · exact dd_row_10_col_10 h r
  · exact dd_row_10_col_11 h r
  · exact dd_row_10_col_12 h r
  · exact dd_row_10_col_13 h r
  · exact dd_row_10_col_14 h r
  · exact dd_row_10_col_15 h r
  · exact dd_row_10_col_16 h r
  · exact dd_row_10_col_17 h r
  · exact dd_row_10_col_18 h r
  · exact dd_row_10_col_19 h r
  · exact dd_row_10_col_20 h r
  · exact dd_row_10_col_21 h r
  · exact dd_row_10_col_22 h r
  · exact dd_row_10_col_23 h r
end ZPN3Rows214
