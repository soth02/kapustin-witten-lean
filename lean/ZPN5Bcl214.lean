import ZPN5Bc214
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
namespace ZPN5214
noncomputable def row_bcl_21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ) * r^2
  | 5 => (-1/1:ℝ) * r^2
  | _ => 0
noncomputable def row_bcl_22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (4/1:ℝ) * h^2 + (1/1:ℝ) * r^2
  | _ => 0
noncomputable def row_bcl_23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (4/1:ℝ) * h^2 + (1/1:ℝ) * r^2
  | _ => 0
theorem bcl_row_21_col_0 (h r : ℝ) : ZPN209.bcl h r 21 (0 : Fin 24) = row_bcl_21 h r 0 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_1 (h r : ℝ) : ZPN209.bcl h r 21 (1 : Fin 24) = row_bcl_21 h r 1 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_2 (h r : ℝ) : ZPN209.bcl h r 21 (2 : Fin 24) = row_bcl_21 h r 2 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_3 (h r : ℝ) : ZPN209.bcl h r 21 (3 : Fin 24) = row_bcl_21 h r 3 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_4 (h r : ℝ) : ZPN209.bcl h r 21 (4 : Fin 24) = row_bcl_21 h r 4 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_5 (h r : ℝ) : ZPN209.bcl h r 21 (5 : Fin 24) = row_bcl_21 h r 5 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_6 (h r : ℝ) : ZPN209.bcl h r 21 (6 : Fin 24) = row_bcl_21 h r 6 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_7 (h r : ℝ) : ZPN209.bcl h r 21 (7 : Fin 24) = row_bcl_21 h r 7 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_8 (h r : ℝ) : ZPN209.bcl h r 21 (8 : Fin 24) = row_bcl_21 h r 8 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_9 (h r : ℝ) : ZPN209.bcl h r 21 (9 : Fin 24) = row_bcl_21 h r 9 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_10 (h r : ℝ) : ZPN209.bcl h r 21 (10 : Fin 24) = row_bcl_21 h r 10 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_11 (h r : ℝ) : ZPN209.bcl h r 21 (11 : Fin 24) = row_bcl_21 h r 11 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_12 (h r : ℝ) : ZPN209.bcl h r 21 (12 : Fin 24) = row_bcl_21 h r 12 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_13 (h r : ℝ) : ZPN209.bcl h r 21 (13 : Fin 24) = row_bcl_21 h r 13 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_14 (h r : ℝ) : ZPN209.bcl h r 21 (14 : Fin 24) = row_bcl_21 h r 14 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_15 (h r : ℝ) : ZPN209.bcl h r 21 (15 : Fin 24) = row_bcl_21 h r 15 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_16 (h r : ℝ) : ZPN209.bcl h r 21 (16 : Fin 24) = row_bcl_21 h r 16 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_17 (h r : ℝ) : ZPN209.bcl h r 21 (17 : Fin 24) = row_bcl_21 h r 17 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_18 (h r : ℝ) : ZPN209.bcl h r 21 (18 : Fin 24) = row_bcl_21 h r 18 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_19 (h r : ℝ) : ZPN209.bcl h r 21 (19 : Fin 24) = row_bcl_21 h r 19 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_20 (h r : ℝ) : ZPN209.bcl h r 21 (20 : Fin 24) = row_bcl_21 h r 20 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_21 (h r : ℝ) : ZPN209.bcl h r 21 (21 : Fin 24) = row_bcl_21 h r 21 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_22 (h r : ℝ) : ZPN209.bcl h r 21 (22 : Fin 24) = row_bcl_21 h r 22 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21_col_23 (h r : ℝ) : ZPN209.bcl h r 21 (23 : Fin 24) = row_bcl_21 h r 23 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_21, ZPN209.ll_row_2, ZPN209.ll_row_4]
  norm_num [row_bcl_21, ZPN209.tab_bc, ZPN209.tab_bc_row21, ZPN209.tab_ll, ZPN209.tab_ll_row2, ZPN209.tab_ll, ZPN209.tab_ll_row4, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_21 (h r : ℝ) (j : Fin 24) : ZPN209.bcl h r 21 j = row_bcl_21 h r j := by
  fin_cases j
  · exact bcl_row_21_col_0 h r
  · exact bcl_row_21_col_1 h r
  · exact bcl_row_21_col_2 h r
  · exact bcl_row_21_col_3 h r
  · exact bcl_row_21_col_4 h r
  · exact bcl_row_21_col_5 h r
  · exact bcl_row_21_col_6 h r
  · exact bcl_row_21_col_7 h r
  · exact bcl_row_21_col_8 h r
  · exact bcl_row_21_col_9 h r
  · exact bcl_row_21_col_10 h r
  · exact bcl_row_21_col_11 h r
  · exact bcl_row_21_col_12 h r
  · exact bcl_row_21_col_13 h r
  · exact bcl_row_21_col_14 h r
  · exact bcl_row_21_col_15 h r
  · exact bcl_row_21_col_16 h r
  · exact bcl_row_21_col_17 h r
  · exact bcl_row_21_col_18 h r
  · exact bcl_row_21_col_19 h r
  · exact bcl_row_21_col_20 h r
  · exact bcl_row_21_col_21 h r
  · exact bcl_row_21_col_22 h r
  · exact bcl_row_21_col_23 h r
theorem bcl_row_22_col_0 (h r : ℝ) : ZPN209.bcl h r 22 (0 : Fin 24) = row_bcl_22 h r 0 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_1 (h r : ℝ) : ZPN209.bcl h r 22 (1 : Fin 24) = row_bcl_22 h r 1 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_2 (h r : ℝ) : ZPN209.bcl h r 22 (2 : Fin 24) = row_bcl_22 h r 2 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_3 (h r : ℝ) : ZPN209.bcl h r 22 (3 : Fin 24) = row_bcl_22 h r 3 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_4 (h r : ℝ) : ZPN209.bcl h r 22 (4 : Fin 24) = row_bcl_22 h r 4 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_5 (h r : ℝ) : ZPN209.bcl h r 22 (5 : Fin 24) = row_bcl_22 h r 5 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_6 (h r : ℝ) : ZPN209.bcl h r 22 (6 : Fin 24) = row_bcl_22 h r 6 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_7 (h r : ℝ) : ZPN209.bcl h r 22 (7 : Fin 24) = row_bcl_22 h r 7 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_8 (h r : ℝ) : ZPN209.bcl h r 22 (8 : Fin 24) = row_bcl_22 h r 8 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_9 (h r : ℝ) : ZPN209.bcl h r 22 (9 : Fin 24) = row_bcl_22 h r 9 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_10 (h r : ℝ) : ZPN209.bcl h r 22 (10 : Fin 24) = row_bcl_22 h r 10 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_11 (h r : ℝ) : ZPN209.bcl h r 22 (11 : Fin 24) = row_bcl_22 h r 11 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_12 (h r : ℝ) : ZPN209.bcl h r 22 (12 : Fin 24) = row_bcl_22 h r 12 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_13 (h r : ℝ) : ZPN209.bcl h r 22 (13 : Fin 24) = row_bcl_22 h r 13 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_14 (h r : ℝ) : ZPN209.bcl h r 22 (14 : Fin 24) = row_bcl_22 h r 14 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_15 (h r : ℝ) : ZPN209.bcl h r 22 (15 : Fin 24) = row_bcl_22 h r 15 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_16 (h r : ℝ) : ZPN209.bcl h r 22 (16 : Fin 24) = row_bcl_22 h r 16 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_17 (h r : ℝ) : ZPN209.bcl h r 22 (17 : Fin 24) = row_bcl_22 h r 17 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_18 (h r : ℝ) : ZPN209.bcl h r 22 (18 : Fin 24) = row_bcl_22 h r 18 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_19 (h r : ℝ) : ZPN209.bcl h r 22 (19 : Fin 24) = row_bcl_22 h r 19 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_20 (h r : ℝ) : ZPN209.bcl h r 22 (20 : Fin 24) = row_bcl_22 h r 20 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_21 (h r : ℝ) : ZPN209.bcl h r 22 (21 : Fin 24) = row_bcl_22 h r 21 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_22 (h r : ℝ) : ZPN209.bcl h r 22 (22 : Fin 24) = row_bcl_22 h r 22 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22_col_23 (h r : ℝ) : ZPN209.bcl h r 22 (23 : Fin 24) = row_bcl_22 h r 23 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN5214.bc_row_22, ZPN209.ll_row_3, ZPN209.ll_row_8]
  norm_num [row_bcl_22, ZPN5214.row_bc_22, ZPN209.tab_ll, ZPN209.tab_ll_row3, ZPN209.tab_ll, ZPN209.tab_ll_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_22 (h r : ℝ) (j : Fin 24) : ZPN209.bcl h r 22 j = row_bcl_22 h r j := by
  fin_cases j
  · exact bcl_row_22_col_0 h r
  · exact bcl_row_22_col_1 h r
  · exact bcl_row_22_col_2 h r
  · exact bcl_row_22_col_3 h r
  · exact bcl_row_22_col_4 h r
  · exact bcl_row_22_col_5 h r
  · exact bcl_row_22_col_6 h r
  · exact bcl_row_22_col_7 h r
  · exact bcl_row_22_col_8 h r
  · exact bcl_row_22_col_9 h r
  · exact bcl_row_22_col_10 h r
  · exact bcl_row_22_col_11 h r
  · exact bcl_row_22_col_12 h r
  · exact bcl_row_22_col_13 h r
  · exact bcl_row_22_col_14 h r
  · exact bcl_row_22_col_15 h r
  · exact bcl_row_22_col_16 h r
  · exact bcl_row_22_col_17 h r
  · exact bcl_row_22_col_18 h r
  · exact bcl_row_22_col_19 h r
  · exact bcl_row_22_col_20 h r
  · exact bcl_row_22_col_21 h r
  · exact bcl_row_22_col_22 h r
  · exact bcl_row_22_col_23 h r
theorem bcl_row_23_col_0 (h r : ℝ) : ZPN209.bcl h r 23 (0 : Fin 24) = row_bcl_23 h r 0 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_1 (h r : ℝ) : ZPN209.bcl h r 23 (1 : Fin 24) = row_bcl_23 h r 1 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_2 (h r : ℝ) : ZPN209.bcl h r 23 (2 : Fin 24) = row_bcl_23 h r 2 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_3 (h r : ℝ) : ZPN209.bcl h r 23 (3 : Fin 24) = row_bcl_23 h r 3 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_4 (h r : ℝ) : ZPN209.bcl h r 23 (4 : Fin 24) = row_bcl_23 h r 4 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_5 (h r : ℝ) : ZPN209.bcl h r 23 (5 : Fin 24) = row_bcl_23 h r 5 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_6 (h r : ℝ) : ZPN209.bcl h r 23 (6 : Fin 24) = row_bcl_23 h r 6 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_7 (h r : ℝ) : ZPN209.bcl h r 23 (7 : Fin 24) = row_bcl_23 h r 7 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_8 (h r : ℝ) : ZPN209.bcl h r 23 (8 : Fin 24) = row_bcl_23 h r 8 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_9 (h r : ℝ) : ZPN209.bcl h r 23 (9 : Fin 24) = row_bcl_23 h r 9 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_10 (h r : ℝ) : ZPN209.bcl h r 23 (10 : Fin 24) = row_bcl_23 h r 10 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_11 (h r : ℝ) : ZPN209.bcl h r 23 (11 : Fin 24) = row_bcl_23 h r 11 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_12 (h r : ℝ) : ZPN209.bcl h r 23 (12 : Fin 24) = row_bcl_23 h r 12 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_13 (h r : ℝ) : ZPN209.bcl h r 23 (13 : Fin 24) = row_bcl_23 h r 13 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_14 (h r : ℝ) : ZPN209.bcl h r 23 (14 : Fin 24) = row_bcl_23 h r 14 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_15 (h r : ℝ) : ZPN209.bcl h r 23 (15 : Fin 24) = row_bcl_23 h r 15 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_16 (h r : ℝ) : ZPN209.bcl h r 23 (16 : Fin 24) = row_bcl_23 h r 16 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_17 (h r : ℝ) : ZPN209.bcl h r 23 (17 : Fin 24) = row_bcl_23 h r 17 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_18 (h r : ℝ) : ZPN209.bcl h r 23 (18 : Fin 24) = row_bcl_23 h r 18 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_19 (h r : ℝ) : ZPN209.bcl h r 23 (19 : Fin 24) = row_bcl_23 h r 19 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_20 (h r : ℝ) : ZPN209.bcl h r 23 (20 : Fin 24) = row_bcl_23 h r 20 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_21 (h r : ℝ) : ZPN209.bcl h r 23 (21 : Fin 24) = row_bcl_23 h r 21 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_22 (h r : ℝ) : ZPN209.bcl h r 23 (22 : Fin 24) = row_bcl_23 h r 22 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23_col_23 (h r : ℝ) : ZPN209.bcl h r 23 (23 : Fin 24) = row_bcl_23 h r 23 := by
  simp only [ZPN209.bcl, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.bc_row_23, ZPN209.ll_row_0, ZPN209.ll_row_7]
  norm_num [row_bcl_23, ZPN209.tab_bc, ZPN209.tab_bc_row23, ZPN209.tab_ll, ZPN209.tab_ll_row0, ZPN209.tab_ll, ZPN209.tab_ll_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bcl_row_23 (h r : ℝ) (j : Fin 24) : ZPN209.bcl h r 23 j = row_bcl_23 h r j := by
  fin_cases j
  · exact bcl_row_23_col_0 h r
  · exact bcl_row_23_col_1 h r
  · exact bcl_row_23_col_2 h r
  · exact bcl_row_23_col_3 h r
  · exact bcl_row_23_col_4 h r
  · exact bcl_row_23_col_5 h r
  · exact bcl_row_23_col_6 h r
  · exact bcl_row_23_col_7 h r
  · exact bcl_row_23_col_8 h r
  · exact bcl_row_23_col_9 h r
  · exact bcl_row_23_col_10 h r
  · exact bcl_row_23_col_11 h r
  · exact bcl_row_23_col_12 h r
  · exact bcl_row_23_col_13 h r
  · exact bcl_row_23_col_14 h r
  · exact bcl_row_23_col_15 h r
  · exact bcl_row_23_col_16 h r
  · exact bcl_row_23_col_17 h r
  · exact bcl_row_23_col_18 h r
  · exact bcl_row_23_col_19 h r
  · exact bcl_row_23_col_20 h r
  · exact bcl_row_23_col_21 h r
  · exact bcl_row_23_col_22 h r
  · exact bcl_row_23_col_23 h r
end ZPN5214
