import ZPN5Gram214
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
namespace ZPN5214
noncomputable def row_yl_6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def row_yl_15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def row_yl_7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (-1/1:ℝ)
  | _ => 0
noncomputable def row_yl_16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 23 => (1/1:ℝ)
  | _ => 0
noncomputable def row_yl_8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ)
  | _ => 0
noncomputable def row_yl_17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 22 => (-1/1:ℝ)
  | _ => 0
theorem yl_row_6_col_0 (h r : ℝ) : ZPN209.yl h r 6 (0 : Fin 24) = row_yl_6 h r 0 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_1 (h r : ℝ) : ZPN209.yl h r 6 (1 : Fin 24) = row_yl_6 h r 1 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_2 (h r : ℝ) : ZPN209.yl h r 6 (2 : Fin 24) = row_yl_6 h r 2 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_3 (h r : ℝ) : ZPN209.yl h r 6 (3 : Fin 24) = row_yl_6 h r 3 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_4 (h r : ℝ) : ZPN209.yl h r 6 (4 : Fin 24) = row_yl_6 h r 4 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_5 (h r : ℝ) : ZPN209.yl h r 6 (5 : Fin 24) = row_yl_6 h r 5 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_6 (h r : ℝ) : ZPN209.yl h r 6 (6 : Fin 24) = row_yl_6 h r 6 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_7 (h r : ℝ) : ZPN209.yl h r 6 (7 : Fin 24) = row_yl_6 h r 7 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_8 (h r : ℝ) : ZPN209.yl h r 6 (8 : Fin 24) = row_yl_6 h r 8 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_9 (h r : ℝ) : ZPN209.yl h r 6 (9 : Fin 24) = row_yl_6 h r 9 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_10 (h r : ℝ) : ZPN209.yl h r 6 (10 : Fin 24) = row_yl_6 h r 10 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_11 (h r : ℝ) : ZPN209.yl h r 6 (11 : Fin 24) = row_yl_6 h r 11 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_12 (h r : ℝ) : ZPN209.yl h r 6 (12 : Fin 24) = row_yl_6 h r 12 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_13 (h r : ℝ) : ZPN209.yl h r 6 (13 : Fin 24) = row_yl_6 h r 13 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_14 (h r : ℝ) : ZPN209.yl h r 6 (14 : Fin 24) = row_yl_6 h r 14 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_15 (h r : ℝ) : ZPN209.yl h r 6 (15 : Fin 24) = row_yl_6 h r 15 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_16 (h r : ℝ) : ZPN209.yl h r 6 (16 : Fin 24) = row_yl_6 h r 16 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_17 (h r : ℝ) : ZPN209.yl h r 6 (17 : Fin 24) = row_yl_6 h r 17 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_18 (h r : ℝ) : ZPN209.yl h r 6 (18 : Fin 24) = row_yl_6 h r 18 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_19 (h r : ℝ) : ZPN209.yl h r 6 (19 : Fin 24) = row_yl_6 h r 19 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_20 (h r : ℝ) : ZPN209.yl h r 6 (20 : Fin 24) = row_yl_6 h r 20 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_21 (h r : ℝ) : ZPN209.yl h r 6 (21 : Fin 24) = row_yl_6 h r 21 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_22 (h r : ℝ) : ZPN209.yl h r 6 (22 : Fin 24) = row_yl_6 h r 22 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6_col_23 (h r : ℝ) : ZPN209.yl h r 6 (23 : Fin 24) = row_yl_6 h r 23 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_6, ZPN209.ll_row_12]
  norm_num [row_yl_6, ZPN209.tab_yy, ZPN209.tab_yy_row6, ZPN209.tab_ll, ZPN209.tab_ll_row12, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_6 (h r : ℝ) (j : Fin 24) : ZPN209.yl h r 6 j = row_yl_6 h r j := by
  fin_cases j
  · exact yl_row_6_col_0 h r
  · exact yl_row_6_col_1 h r
  · exact yl_row_6_col_2 h r
  · exact yl_row_6_col_3 h r
  · exact yl_row_6_col_4 h r
  · exact yl_row_6_col_5 h r
  · exact yl_row_6_col_6 h r
  · exact yl_row_6_col_7 h r
  · exact yl_row_6_col_8 h r
  · exact yl_row_6_col_9 h r
  · exact yl_row_6_col_10 h r
  · exact yl_row_6_col_11 h r
  · exact yl_row_6_col_12 h r
  · exact yl_row_6_col_13 h r
  · exact yl_row_6_col_14 h r
  · exact yl_row_6_col_15 h r
  · exact yl_row_6_col_16 h r
  · exact yl_row_6_col_17 h r
  · exact yl_row_6_col_18 h r
  · exact yl_row_6_col_19 h r
  · exact yl_row_6_col_20 h r
  · exact yl_row_6_col_21 h r
  · exact yl_row_6_col_22 h r
  · exact yl_row_6_col_23 h r
theorem yl_row_15_col_0 (h r : ℝ) : ZPN209.yl h r 15 (0 : Fin 24) = row_yl_15 h r 0 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_1 (h r : ℝ) : ZPN209.yl h r 15 (1 : Fin 24) = row_yl_15 h r 1 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_2 (h r : ℝ) : ZPN209.yl h r 15 (2 : Fin 24) = row_yl_15 h r 2 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_3 (h r : ℝ) : ZPN209.yl h r 15 (3 : Fin 24) = row_yl_15 h r 3 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_4 (h r : ℝ) : ZPN209.yl h r 15 (4 : Fin 24) = row_yl_15 h r 4 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_5 (h r : ℝ) : ZPN209.yl h r 15 (5 : Fin 24) = row_yl_15 h r 5 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_6 (h r : ℝ) : ZPN209.yl h r 15 (6 : Fin 24) = row_yl_15 h r 6 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_7 (h r : ℝ) : ZPN209.yl h r 15 (7 : Fin 24) = row_yl_15 h r 7 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_8 (h r : ℝ) : ZPN209.yl h r 15 (8 : Fin 24) = row_yl_15 h r 8 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_9 (h r : ℝ) : ZPN209.yl h r 15 (9 : Fin 24) = row_yl_15 h r 9 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_10 (h r : ℝ) : ZPN209.yl h r 15 (10 : Fin 24) = row_yl_15 h r 10 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_11 (h r : ℝ) : ZPN209.yl h r 15 (11 : Fin 24) = row_yl_15 h r 11 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_12 (h r : ℝ) : ZPN209.yl h r 15 (12 : Fin 24) = row_yl_15 h r 12 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_13 (h r : ℝ) : ZPN209.yl h r 15 (13 : Fin 24) = row_yl_15 h r 13 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_14 (h r : ℝ) : ZPN209.yl h r 15 (14 : Fin 24) = row_yl_15 h r 14 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_15 (h r : ℝ) : ZPN209.yl h r 15 (15 : Fin 24) = row_yl_15 h r 15 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_16 (h r : ℝ) : ZPN209.yl h r 15 (16 : Fin 24) = row_yl_15 h r 16 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_17 (h r : ℝ) : ZPN209.yl h r 15 (17 : Fin 24) = row_yl_15 h r 17 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_18 (h r : ℝ) : ZPN209.yl h r 15 (18 : Fin 24) = row_yl_15 h r 18 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_19 (h r : ℝ) : ZPN209.yl h r 15 (19 : Fin 24) = row_yl_15 h r 19 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_20 (h r : ℝ) : ZPN209.yl h r 15 (20 : Fin 24) = row_yl_15 h r 20 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_21 (h r : ℝ) : ZPN209.yl h r 15 (21 : Fin 24) = row_yl_15 h r 21 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_22 (h r : ℝ) : ZPN209.yl h r 15 (22 : Fin 24) = row_yl_15 h r 22 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15_col_23 (h r : ℝ) : ZPN209.yl h r 15 (23 : Fin 24) = row_yl_15 h r 23 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_15, ZPN209.ll_row_21]
  norm_num [row_yl_15, ZPN209.tab_yy, ZPN209.tab_yy_row15, ZPN209.tab_ll, ZPN209.tab_ll_row21, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_15 (h r : ℝ) (j : Fin 24) : ZPN209.yl h r 15 j = row_yl_15 h r j := by
  fin_cases j
  · exact yl_row_15_col_0 h r
  · exact yl_row_15_col_1 h r
  · exact yl_row_15_col_2 h r
  · exact yl_row_15_col_3 h r
  · exact yl_row_15_col_4 h r
  · exact yl_row_15_col_5 h r
  · exact yl_row_15_col_6 h r
  · exact yl_row_15_col_7 h r
  · exact yl_row_15_col_8 h r
  · exact yl_row_15_col_9 h r
  · exact yl_row_15_col_10 h r
  · exact yl_row_15_col_11 h r
  · exact yl_row_15_col_12 h r
  · exact yl_row_15_col_13 h r
  · exact yl_row_15_col_14 h r
  · exact yl_row_15_col_15 h r
  · exact yl_row_15_col_16 h r
  · exact yl_row_15_col_17 h r
  · exact yl_row_15_col_18 h r
  · exact yl_row_15_col_19 h r
  · exact yl_row_15_col_20 h r
  · exact yl_row_15_col_21 h r
  · exact yl_row_15_col_22 h r
  · exact yl_row_15_col_23 h r
theorem yl_row_7_col_0 (h r : ℝ) : ZPN209.yl h r 7 (0 : Fin 24) = row_yl_7 h r 0 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_1 (h r : ℝ) : ZPN209.yl h r 7 (1 : Fin 24) = row_yl_7 h r 1 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_2 (h r : ℝ) : ZPN209.yl h r 7 (2 : Fin 24) = row_yl_7 h r 2 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_3 (h r : ℝ) : ZPN209.yl h r 7 (3 : Fin 24) = row_yl_7 h r 3 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_4 (h r : ℝ) : ZPN209.yl h r 7 (4 : Fin 24) = row_yl_7 h r 4 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_5 (h r : ℝ) : ZPN209.yl h r 7 (5 : Fin 24) = row_yl_7 h r 5 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_6 (h r : ℝ) : ZPN209.yl h r 7 (6 : Fin 24) = row_yl_7 h r 6 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_7 (h r : ℝ) : ZPN209.yl h r 7 (7 : Fin 24) = row_yl_7 h r 7 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_8 (h r : ℝ) : ZPN209.yl h r 7 (8 : Fin 24) = row_yl_7 h r 8 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_9 (h r : ℝ) : ZPN209.yl h r 7 (9 : Fin 24) = row_yl_7 h r 9 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_10 (h r : ℝ) : ZPN209.yl h r 7 (10 : Fin 24) = row_yl_7 h r 10 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_11 (h r : ℝ) : ZPN209.yl h r 7 (11 : Fin 24) = row_yl_7 h r 11 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_12 (h r : ℝ) : ZPN209.yl h r 7 (12 : Fin 24) = row_yl_7 h r 12 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_13 (h r : ℝ) : ZPN209.yl h r 7 (13 : Fin 24) = row_yl_7 h r 13 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_14 (h r : ℝ) : ZPN209.yl h r 7 (14 : Fin 24) = row_yl_7 h r 14 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_15 (h r : ℝ) : ZPN209.yl h r 7 (15 : Fin 24) = row_yl_7 h r 15 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_16 (h r : ℝ) : ZPN209.yl h r 7 (16 : Fin 24) = row_yl_7 h r 16 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_17 (h r : ℝ) : ZPN209.yl h r 7 (17 : Fin 24) = row_yl_7 h r 17 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_18 (h r : ℝ) : ZPN209.yl h r 7 (18 : Fin 24) = row_yl_7 h r 18 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_19 (h r : ℝ) : ZPN209.yl h r 7 (19 : Fin 24) = row_yl_7 h r 19 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_20 (h r : ℝ) : ZPN209.yl h r 7 (20 : Fin 24) = row_yl_7 h r 20 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_21 (h r : ℝ) : ZPN209.yl h r 7 (21 : Fin 24) = row_yl_7 h r 21 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_22 (h r : ℝ) : ZPN209.yl h r 7 (22 : Fin 24) = row_yl_7 h r 22 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7_col_23 (h r : ℝ) : ZPN209.yl h r 7 (23 : Fin 24) = row_yl_7 h r 23 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_7, ZPN209.ll_row_13]
  norm_num [row_yl_7, ZPN209.tab_yy, ZPN209.tab_yy_row7, ZPN209.tab_ll, ZPN209.tab_ll_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_7 (h r : ℝ) (j : Fin 24) : ZPN209.yl h r 7 j = row_yl_7 h r j := by
  fin_cases j
  · exact yl_row_7_col_0 h r
  · exact yl_row_7_col_1 h r
  · exact yl_row_7_col_2 h r
  · exact yl_row_7_col_3 h r
  · exact yl_row_7_col_4 h r
  · exact yl_row_7_col_5 h r
  · exact yl_row_7_col_6 h r
  · exact yl_row_7_col_7 h r
  · exact yl_row_7_col_8 h r
  · exact yl_row_7_col_9 h r
  · exact yl_row_7_col_10 h r
  · exact yl_row_7_col_11 h r
  · exact yl_row_7_col_12 h r
  · exact yl_row_7_col_13 h r
  · exact yl_row_7_col_14 h r
  · exact yl_row_7_col_15 h r
  · exact yl_row_7_col_16 h r
  · exact yl_row_7_col_17 h r
  · exact yl_row_7_col_18 h r
  · exact yl_row_7_col_19 h r
  · exact yl_row_7_col_20 h r
  · exact yl_row_7_col_21 h r
  · exact yl_row_7_col_22 h r
  · exact yl_row_7_col_23 h r
theorem yl_row_16_col_0 (h r : ℝ) : ZPN209.yl h r 16 (0 : Fin 24) = row_yl_16 h r 0 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_1 (h r : ℝ) : ZPN209.yl h r 16 (1 : Fin 24) = row_yl_16 h r 1 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_2 (h r : ℝ) : ZPN209.yl h r 16 (2 : Fin 24) = row_yl_16 h r 2 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_3 (h r : ℝ) : ZPN209.yl h r 16 (3 : Fin 24) = row_yl_16 h r 3 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_4 (h r : ℝ) : ZPN209.yl h r 16 (4 : Fin 24) = row_yl_16 h r 4 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_5 (h r : ℝ) : ZPN209.yl h r 16 (5 : Fin 24) = row_yl_16 h r 5 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_6 (h r : ℝ) : ZPN209.yl h r 16 (6 : Fin 24) = row_yl_16 h r 6 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_7 (h r : ℝ) : ZPN209.yl h r 16 (7 : Fin 24) = row_yl_16 h r 7 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_8 (h r : ℝ) : ZPN209.yl h r 16 (8 : Fin 24) = row_yl_16 h r 8 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_9 (h r : ℝ) : ZPN209.yl h r 16 (9 : Fin 24) = row_yl_16 h r 9 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_10 (h r : ℝ) : ZPN209.yl h r 16 (10 : Fin 24) = row_yl_16 h r 10 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_11 (h r : ℝ) : ZPN209.yl h r 16 (11 : Fin 24) = row_yl_16 h r 11 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_12 (h r : ℝ) : ZPN209.yl h r 16 (12 : Fin 24) = row_yl_16 h r 12 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_13 (h r : ℝ) : ZPN209.yl h r 16 (13 : Fin 24) = row_yl_16 h r 13 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_14 (h r : ℝ) : ZPN209.yl h r 16 (14 : Fin 24) = row_yl_16 h r 14 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_15 (h r : ℝ) : ZPN209.yl h r 16 (15 : Fin 24) = row_yl_16 h r 15 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_16 (h r : ℝ) : ZPN209.yl h r 16 (16 : Fin 24) = row_yl_16 h r 16 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_17 (h r : ℝ) : ZPN209.yl h r 16 (17 : Fin 24) = row_yl_16 h r 17 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_18 (h r : ℝ) : ZPN209.yl h r 16 (18 : Fin 24) = row_yl_16 h r 18 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_19 (h r : ℝ) : ZPN209.yl h r 16 (19 : Fin 24) = row_yl_16 h r 19 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_20 (h r : ℝ) : ZPN209.yl h r 16 (20 : Fin 24) = row_yl_16 h r 20 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_21 (h r : ℝ) : ZPN209.yl h r 16 (21 : Fin 24) = row_yl_16 h r 21 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_22 (h r : ℝ) : ZPN209.yl h r 16 (22 : Fin 24) = row_yl_16 h r 22 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16_col_23 (h r : ℝ) : ZPN209.yl h r 16 (23 : Fin 24) = row_yl_16 h r 23 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_16, ZPN209.ll_row_22]
  norm_num [row_yl_16, ZPN209.tab_yy, ZPN209.tab_yy_row16, ZPN209.tab_ll, ZPN209.tab_ll_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_16 (h r : ℝ) (j : Fin 24) : ZPN209.yl h r 16 j = row_yl_16 h r j := by
  fin_cases j
  · exact yl_row_16_col_0 h r
  · exact yl_row_16_col_1 h r
  · exact yl_row_16_col_2 h r
  · exact yl_row_16_col_3 h r
  · exact yl_row_16_col_4 h r
  · exact yl_row_16_col_5 h r
  · exact yl_row_16_col_6 h r
  · exact yl_row_16_col_7 h r
  · exact yl_row_16_col_8 h r
  · exact yl_row_16_col_9 h r
  · exact yl_row_16_col_10 h r
  · exact yl_row_16_col_11 h r
  · exact yl_row_16_col_12 h r
  · exact yl_row_16_col_13 h r
  · exact yl_row_16_col_14 h r
  · exact yl_row_16_col_15 h r
  · exact yl_row_16_col_16 h r
  · exact yl_row_16_col_17 h r
  · exact yl_row_16_col_18 h r
  · exact yl_row_16_col_19 h r
  · exact yl_row_16_col_20 h r
  · exact yl_row_16_col_21 h r
  · exact yl_row_16_col_22 h r
  · exact yl_row_16_col_23 h r
theorem yl_row_8_col_0 (h r : ℝ) : ZPN209.yl h r 8 (0 : Fin 24) = row_yl_8 h r 0 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_1 (h r : ℝ) : ZPN209.yl h r 8 (1 : Fin 24) = row_yl_8 h r 1 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_2 (h r : ℝ) : ZPN209.yl h r 8 (2 : Fin 24) = row_yl_8 h r 2 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_3 (h r : ℝ) : ZPN209.yl h r 8 (3 : Fin 24) = row_yl_8 h r 3 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_4 (h r : ℝ) : ZPN209.yl h r 8 (4 : Fin 24) = row_yl_8 h r 4 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_5 (h r : ℝ) : ZPN209.yl h r 8 (5 : Fin 24) = row_yl_8 h r 5 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_6 (h r : ℝ) : ZPN209.yl h r 8 (6 : Fin 24) = row_yl_8 h r 6 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_7 (h r : ℝ) : ZPN209.yl h r 8 (7 : Fin 24) = row_yl_8 h r 7 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_8 (h r : ℝ) : ZPN209.yl h r 8 (8 : Fin 24) = row_yl_8 h r 8 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_9 (h r : ℝ) : ZPN209.yl h r 8 (9 : Fin 24) = row_yl_8 h r 9 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_10 (h r : ℝ) : ZPN209.yl h r 8 (10 : Fin 24) = row_yl_8 h r 10 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_11 (h r : ℝ) : ZPN209.yl h r 8 (11 : Fin 24) = row_yl_8 h r 11 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_12 (h r : ℝ) : ZPN209.yl h r 8 (12 : Fin 24) = row_yl_8 h r 12 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_13 (h r : ℝ) : ZPN209.yl h r 8 (13 : Fin 24) = row_yl_8 h r 13 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_14 (h r : ℝ) : ZPN209.yl h r 8 (14 : Fin 24) = row_yl_8 h r 14 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_15 (h r : ℝ) : ZPN209.yl h r 8 (15 : Fin 24) = row_yl_8 h r 15 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_16 (h r : ℝ) : ZPN209.yl h r 8 (16 : Fin 24) = row_yl_8 h r 16 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_17 (h r : ℝ) : ZPN209.yl h r 8 (17 : Fin 24) = row_yl_8 h r 17 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_18 (h r : ℝ) : ZPN209.yl h r 8 (18 : Fin 24) = row_yl_8 h r 18 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_19 (h r : ℝ) : ZPN209.yl h r 8 (19 : Fin 24) = row_yl_8 h r 19 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_20 (h r : ℝ) : ZPN209.yl h r 8 (20 : Fin 24) = row_yl_8 h r 20 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_21 (h r : ℝ) : ZPN209.yl h r 8 (21 : Fin 24) = row_yl_8 h r 21 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_22 (h r : ℝ) : ZPN209.yl h r 8 (22 : Fin 24) = row_yl_8 h r 22 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8_col_23 (h r : ℝ) : ZPN209.yl h r 8 (23 : Fin 24) = row_yl_8 h r 23 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_8, ZPN209.ll_row_14]
  norm_num [row_yl_8, ZPN209.tab_yy, ZPN209.tab_yy_row8, ZPN209.tab_ll, ZPN209.tab_ll_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_8 (h r : ℝ) (j : Fin 24) : ZPN209.yl h r 8 j = row_yl_8 h r j := by
  fin_cases j
  · exact yl_row_8_col_0 h r
  · exact yl_row_8_col_1 h r
  · exact yl_row_8_col_2 h r
  · exact yl_row_8_col_3 h r
  · exact yl_row_8_col_4 h r
  · exact yl_row_8_col_5 h r
  · exact yl_row_8_col_6 h r
  · exact yl_row_8_col_7 h r
  · exact yl_row_8_col_8 h r
  · exact yl_row_8_col_9 h r
  · exact yl_row_8_col_10 h r
  · exact yl_row_8_col_11 h r
  · exact yl_row_8_col_12 h r
  · exact yl_row_8_col_13 h r
  · exact yl_row_8_col_14 h r
  · exact yl_row_8_col_15 h r
  · exact yl_row_8_col_16 h r
  · exact yl_row_8_col_17 h r
  · exact yl_row_8_col_18 h r
  · exact yl_row_8_col_19 h r
  · exact yl_row_8_col_20 h r
  · exact yl_row_8_col_21 h r
  · exact yl_row_8_col_22 h r
  · exact yl_row_8_col_23 h r
theorem yl_row_17_col_0 (h r : ℝ) : ZPN209.yl h r 17 (0 : Fin 24) = row_yl_17 h r 0 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_1 (h r : ℝ) : ZPN209.yl h r 17 (1 : Fin 24) = row_yl_17 h r 1 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_2 (h r : ℝ) : ZPN209.yl h r 17 (2 : Fin 24) = row_yl_17 h r 2 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_3 (h r : ℝ) : ZPN209.yl h r 17 (3 : Fin 24) = row_yl_17 h r 3 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_4 (h r : ℝ) : ZPN209.yl h r 17 (4 : Fin 24) = row_yl_17 h r 4 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_5 (h r : ℝ) : ZPN209.yl h r 17 (5 : Fin 24) = row_yl_17 h r 5 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_6 (h r : ℝ) : ZPN209.yl h r 17 (6 : Fin 24) = row_yl_17 h r 6 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_7 (h r : ℝ) : ZPN209.yl h r 17 (7 : Fin 24) = row_yl_17 h r 7 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_8 (h r : ℝ) : ZPN209.yl h r 17 (8 : Fin 24) = row_yl_17 h r 8 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_9 (h r : ℝ) : ZPN209.yl h r 17 (9 : Fin 24) = row_yl_17 h r 9 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_10 (h r : ℝ) : ZPN209.yl h r 17 (10 : Fin 24) = row_yl_17 h r 10 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_11 (h r : ℝ) : ZPN209.yl h r 17 (11 : Fin 24) = row_yl_17 h r 11 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_12 (h r : ℝ) : ZPN209.yl h r 17 (12 : Fin 24) = row_yl_17 h r 12 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_13 (h r : ℝ) : ZPN209.yl h r 17 (13 : Fin 24) = row_yl_17 h r 13 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_14 (h r : ℝ) : ZPN209.yl h r 17 (14 : Fin 24) = row_yl_17 h r 14 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_15 (h r : ℝ) : ZPN209.yl h r 17 (15 : Fin 24) = row_yl_17 h r 15 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_16 (h r : ℝ) : ZPN209.yl h r 17 (16 : Fin 24) = row_yl_17 h r 16 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_17 (h r : ℝ) : ZPN209.yl h r 17 (17 : Fin 24) = row_yl_17 h r 17 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_18 (h r : ℝ) : ZPN209.yl h r 17 (18 : Fin 24) = row_yl_17 h r 18 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_19 (h r : ℝ) : ZPN209.yl h r 17 (19 : Fin 24) = row_yl_17 h r 19 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_20 (h r : ℝ) : ZPN209.yl h r 17 (20 : Fin 24) = row_yl_17 h r 20 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_21 (h r : ℝ) : ZPN209.yl h r 17 (21 : Fin 24) = row_yl_17 h r 21 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_22 (h r : ℝ) : ZPN209.yl h r 17 (22 : Fin 24) = row_yl_17 h r 22 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17_col_23 (h r : ℝ) : ZPN209.yl h r 17 (23 : Fin 24) = row_yl_17 h r 23 := by
  simp only [ZPN209.yl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.yy_row_17, ZPN209.ll_row_23]
  norm_num [row_yl_17, ZPN209.tab_yy, ZPN209.tab_yy_row17, ZPN209.tab_ll, ZPN209.tab_ll_row23, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem yl_row_17 (h r : ℝ) (j : Fin 24) : ZPN209.yl h r 17 j = row_yl_17 h r j := by
  fin_cases j
  · exact yl_row_17_col_0 h r
  · exact yl_row_17_col_1 h r
  · exact yl_row_17_col_2 h r
  · exact yl_row_17_col_3 h r
  · exact yl_row_17_col_4 h r
  · exact yl_row_17_col_5 h r
  · exact yl_row_17_col_6 h r
  · exact yl_row_17_col_7 h r
  · exact yl_row_17_col_8 h r
  · exact yl_row_17_col_9 h r
  · exact yl_row_17_col_10 h r
  · exact yl_row_17_col_11 h r
  · exact yl_row_17_col_12 h r
  · exact yl_row_17_col_13 h r
  · exact yl_row_17_col_14 h r
  · exact yl_row_17_col_15 h r
  · exact yl_row_17_col_16 h r
  · exact yl_row_17_col_17 h r
  · exact yl_row_17_col_18 h r
  · exact yl_row_17_col_19 h r
  · exact yl_row_17_col_20 h r
  · exact yl_row_17_col_21 h r
  · exact yl_row_17_col_22 h r
  · exact yl_row_17_col_23 h r
end ZPN5214
