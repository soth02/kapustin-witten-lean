import ZPN5Xyl214
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
namespace ZPN5214
noncomputable def row_xtx_15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ)
  | 5 => (-1/1:ℝ)
  | _ => 0
noncomputable def row_xtx_16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ)
  | _ => 0
noncomputable def row_xtx_17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ)
  | _ => 0
theorem xtx_row_15_col_0 (h r : ℝ) : ZPN209.xtx h r 15 (0 : Fin 24) = row_xtx_15 h r 0 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_1 (h r : ℝ) : ZPN209.xtx h r 15 (1 : Fin 24) = row_xtx_15 h r 1 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_2 (h r : ℝ) : ZPN209.xtx h r 15 (2 : Fin 24) = row_xtx_15 h r 2 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_3 (h r : ℝ) : ZPN209.xtx h r 15 (3 : Fin 24) = row_xtx_15 h r 3 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_4 (h r : ℝ) : ZPN209.xtx h r 15 (4 : Fin 24) = row_xtx_15 h r 4 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_5 (h r : ℝ) : ZPN209.xtx h r 15 (5 : Fin 24) = row_xtx_15 h r 5 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_6 (h r : ℝ) : ZPN209.xtx h r 15 (6 : Fin 24) = row_xtx_15 h r 6 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_7 (h r : ℝ) : ZPN209.xtx h r 15 (7 : Fin 24) = row_xtx_15 h r 7 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_8 (h r : ℝ) : ZPN209.xtx h r 15 (8 : Fin 24) = row_xtx_15 h r 8 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_9 (h r : ℝ) : ZPN209.xtx h r 15 (9 : Fin 24) = row_xtx_15 h r 9 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_10 (h r : ℝ) : ZPN209.xtx h r 15 (10 : Fin 24) = row_xtx_15 h r 10 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_11 (h r : ℝ) : ZPN209.xtx h r 15 (11 : Fin 24) = row_xtx_15 h r 11 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_12 (h r : ℝ) : ZPN209.xtx h r 15 (12 : Fin 24) = row_xtx_15 h r 12 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_13 (h r : ℝ) : ZPN209.xtx h r 15 (13 : Fin 24) = row_xtx_15 h r 13 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_14 (h r : ℝ) : ZPN209.xtx h r 15 (14 : Fin 24) = row_xtx_15 h r 14 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_15 (h r : ℝ) : ZPN209.xtx h r 15 (15 : Fin 24) = row_xtx_15 h r 15 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_16 (h r : ℝ) : ZPN209.xtx h r 15 (16 : Fin 24) = row_xtx_15 h r 16 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_17 (h r : ℝ) : ZPN209.xtx h r 15 (17 : Fin 24) = row_xtx_15 h r 17 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_18 (h r : ℝ) : ZPN209.xtx h r 15 (18 : Fin 24) = row_xtx_15 h r 18 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_19 (h r : ℝ) : ZPN209.xtx h r 15 (19 : Fin 24) = row_xtx_15 h r 19 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_20 (h r : ℝ) : ZPN209.xtx h r 15 (20 : Fin 24) = row_xtx_15 h r 20 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_21 (h r : ℝ) : ZPN209.xtx h r 15 (21 : Fin 24) = row_xtx_15 h r 21 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_22 (h r : ℝ) : ZPN209.xtx h r 15 (22 : Fin 24) = row_xtx_15 h r 22 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15_col_23 (h r : ℝ) : ZPN209.xtx h r 15 (23 : Fin 24) = row_xtx_15 h r 23 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_15, ZPN209.tx_row_6]
  norm_num [row_xtx_15, ZPN209.tab_xx, ZPN209.tab_xx_row15, ZPN209.tab_tx, ZPN209.tab_tx_row6, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_15 (h r : ℝ) (j : Fin 24) : ZPN209.xtx h r 15 j = row_xtx_15 h r j := by
  fin_cases j
  · exact xtx_row_15_col_0 h r
  · exact xtx_row_15_col_1 h r
  · exact xtx_row_15_col_2 h r
  · exact xtx_row_15_col_3 h r
  · exact xtx_row_15_col_4 h r
  · exact xtx_row_15_col_5 h r
  · exact xtx_row_15_col_6 h r
  · exact xtx_row_15_col_7 h r
  · exact xtx_row_15_col_8 h r
  · exact xtx_row_15_col_9 h r
  · exact xtx_row_15_col_10 h r
  · exact xtx_row_15_col_11 h r
  · exact xtx_row_15_col_12 h r
  · exact xtx_row_15_col_13 h r
  · exact xtx_row_15_col_14 h r
  · exact xtx_row_15_col_15 h r
  · exact xtx_row_15_col_16 h r
  · exact xtx_row_15_col_17 h r
  · exact xtx_row_15_col_18 h r
  · exact xtx_row_15_col_19 h r
  · exact xtx_row_15_col_20 h r
  · exact xtx_row_15_col_21 h r
  · exact xtx_row_15_col_22 h r
  · exact xtx_row_15_col_23 h r
theorem xtx_row_16_col_0 (h r : ℝ) : ZPN209.xtx h r 16 (0 : Fin 24) = row_xtx_16 h r 0 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_1 (h r : ℝ) : ZPN209.xtx h r 16 (1 : Fin 24) = row_xtx_16 h r 1 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_2 (h r : ℝ) : ZPN209.xtx h r 16 (2 : Fin 24) = row_xtx_16 h r 2 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_3 (h r : ℝ) : ZPN209.xtx h r 16 (3 : Fin 24) = row_xtx_16 h r 3 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_4 (h r : ℝ) : ZPN209.xtx h r 16 (4 : Fin 24) = row_xtx_16 h r 4 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_5 (h r : ℝ) : ZPN209.xtx h r 16 (5 : Fin 24) = row_xtx_16 h r 5 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_6 (h r : ℝ) : ZPN209.xtx h r 16 (6 : Fin 24) = row_xtx_16 h r 6 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_7 (h r : ℝ) : ZPN209.xtx h r 16 (7 : Fin 24) = row_xtx_16 h r 7 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_8 (h r : ℝ) : ZPN209.xtx h r 16 (8 : Fin 24) = row_xtx_16 h r 8 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_9 (h r : ℝ) : ZPN209.xtx h r 16 (9 : Fin 24) = row_xtx_16 h r 9 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_10 (h r : ℝ) : ZPN209.xtx h r 16 (10 : Fin 24) = row_xtx_16 h r 10 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_11 (h r : ℝ) : ZPN209.xtx h r 16 (11 : Fin 24) = row_xtx_16 h r 11 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_12 (h r : ℝ) : ZPN209.xtx h r 16 (12 : Fin 24) = row_xtx_16 h r 12 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_13 (h r : ℝ) : ZPN209.xtx h r 16 (13 : Fin 24) = row_xtx_16 h r 13 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_14 (h r : ℝ) : ZPN209.xtx h r 16 (14 : Fin 24) = row_xtx_16 h r 14 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_15 (h r : ℝ) : ZPN209.xtx h r 16 (15 : Fin 24) = row_xtx_16 h r 15 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_16 (h r : ℝ) : ZPN209.xtx h r 16 (16 : Fin 24) = row_xtx_16 h r 16 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_17 (h r : ℝ) : ZPN209.xtx h r 16 (17 : Fin 24) = row_xtx_16 h r 17 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_18 (h r : ℝ) : ZPN209.xtx h r 16 (18 : Fin 24) = row_xtx_16 h r 18 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_19 (h r : ℝ) : ZPN209.xtx h r 16 (19 : Fin 24) = row_xtx_16 h r 19 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_20 (h r : ℝ) : ZPN209.xtx h r 16 (20 : Fin 24) = row_xtx_16 h r 20 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_21 (h r : ℝ) : ZPN209.xtx h r 16 (21 : Fin 24) = row_xtx_16 h r 21 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_22 (h r : ℝ) : ZPN209.xtx h r 16 (22 : Fin 24) = row_xtx_16 h r 22 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16_col_23 (h r : ℝ) : ZPN209.xtx h r 16 (23 : Fin 24) = row_xtx_16 h r 23 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_16, ZPN209.tx_row_7]
  norm_num [row_xtx_16, ZPN209.tab_xx, ZPN209.tab_xx_row16, ZPN209.tab_tx, ZPN209.tab_tx_row7, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_16 (h r : ℝ) (j : Fin 24) : ZPN209.xtx h r 16 j = row_xtx_16 h r j := by
  fin_cases j
  · exact xtx_row_16_col_0 h r
  · exact xtx_row_16_col_1 h r
  · exact xtx_row_16_col_2 h r
  · exact xtx_row_16_col_3 h r
  · exact xtx_row_16_col_4 h r
  · exact xtx_row_16_col_5 h r
  · exact xtx_row_16_col_6 h r
  · exact xtx_row_16_col_7 h r
  · exact xtx_row_16_col_8 h r
  · exact xtx_row_16_col_9 h r
  · exact xtx_row_16_col_10 h r
  · exact xtx_row_16_col_11 h r
  · exact xtx_row_16_col_12 h r
  · exact xtx_row_16_col_13 h r
  · exact xtx_row_16_col_14 h r
  · exact xtx_row_16_col_15 h r
  · exact xtx_row_16_col_16 h r
  · exact xtx_row_16_col_17 h r
  · exact xtx_row_16_col_18 h r
  · exact xtx_row_16_col_19 h r
  · exact xtx_row_16_col_20 h r
  · exact xtx_row_16_col_21 h r
  · exact xtx_row_16_col_22 h r
  · exact xtx_row_16_col_23 h r
theorem xtx_row_17_col_0 (h r : ℝ) : ZPN209.xtx h r 17 (0 : Fin 24) = row_xtx_17 h r 0 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_1 (h r : ℝ) : ZPN209.xtx h r 17 (1 : Fin 24) = row_xtx_17 h r 1 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_2 (h r : ℝ) : ZPN209.xtx h r 17 (2 : Fin 24) = row_xtx_17 h r 2 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_3 (h r : ℝ) : ZPN209.xtx h r 17 (3 : Fin 24) = row_xtx_17 h r 3 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_4 (h r : ℝ) : ZPN209.xtx h r 17 (4 : Fin 24) = row_xtx_17 h r 4 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_5 (h r : ℝ) : ZPN209.xtx h r 17 (5 : Fin 24) = row_xtx_17 h r 5 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_6 (h r : ℝ) : ZPN209.xtx h r 17 (6 : Fin 24) = row_xtx_17 h r 6 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_7 (h r : ℝ) : ZPN209.xtx h r 17 (7 : Fin 24) = row_xtx_17 h r 7 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_8 (h r : ℝ) : ZPN209.xtx h r 17 (8 : Fin 24) = row_xtx_17 h r 8 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_9 (h r : ℝ) : ZPN209.xtx h r 17 (9 : Fin 24) = row_xtx_17 h r 9 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_10 (h r : ℝ) : ZPN209.xtx h r 17 (10 : Fin 24) = row_xtx_17 h r 10 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_11 (h r : ℝ) : ZPN209.xtx h r 17 (11 : Fin 24) = row_xtx_17 h r 11 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_12 (h r : ℝ) : ZPN209.xtx h r 17 (12 : Fin 24) = row_xtx_17 h r 12 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_13 (h r : ℝ) : ZPN209.xtx h r 17 (13 : Fin 24) = row_xtx_17 h r 13 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_14 (h r : ℝ) : ZPN209.xtx h r 17 (14 : Fin 24) = row_xtx_17 h r 14 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_15 (h r : ℝ) : ZPN209.xtx h r 17 (15 : Fin 24) = row_xtx_17 h r 15 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_16 (h r : ℝ) : ZPN209.xtx h r 17 (16 : Fin 24) = row_xtx_17 h r 16 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_17 (h r : ℝ) : ZPN209.xtx h r 17 (17 : Fin 24) = row_xtx_17 h r 17 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_18 (h r : ℝ) : ZPN209.xtx h r 17 (18 : Fin 24) = row_xtx_17 h r 18 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_19 (h r : ℝ) : ZPN209.xtx h r 17 (19 : Fin 24) = row_xtx_17 h r 19 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_20 (h r : ℝ) : ZPN209.xtx h r 17 (20 : Fin 24) = row_xtx_17 h r 20 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_21 (h r : ℝ) : ZPN209.xtx h r 17 (21 : Fin 24) = row_xtx_17 h r 21 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_22 (h r : ℝ) : ZPN209.xtx h r 17 (22 : Fin 24) = row_xtx_17 h r 22 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17_col_23 (h r : ℝ) : ZPN209.xtx h r 17 (23 : Fin 24) = row_xtx_17 h r 23 := by
  simp only [ZPN209.xtx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.xx_row_17, ZPN209.tx_row_8]
  norm_num [row_xtx_17, ZPN209.tab_xx, ZPN209.tab_xx_row17, ZPN209.tab_tx, ZPN209.tab_tx_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem xtx_row_17 (h r : ℝ) (j : Fin 24) : ZPN209.xtx h r 17 j = row_xtx_17 h r j := by
  fin_cases j
  · exact xtx_row_17_col_0 h r
  · exact xtx_row_17_col_1 h r
  · exact xtx_row_17_col_2 h r
  · exact xtx_row_17_col_3 h r
  · exact xtx_row_17_col_4 h r
  · exact xtx_row_17_col_5 h r
  · exact xtx_row_17_col_6 h r
  · exact xtx_row_17_col_7 h r
  · exact xtx_row_17_col_8 h r
  · exact xtx_row_17_col_9 h r
  · exact xtx_row_17_col_10 h r
  · exact xtx_row_17_col_11 h r
  · exact xtx_row_17_col_12 h r
  · exact xtx_row_17_col_13 h r
  · exact xtx_row_17_col_14 h r
  · exact xtx_row_17_col_15 h r
  · exact xtx_row_17_col_16 h r
  · exact xtx_row_17_col_17 h r
  · exact xtx_row_17_col_18 h r
  · exact xtx_row_17_col_19 h r
  · exact xtx_row_17_col_20 h r
  · exact xtx_row_17_col_21 h r
  · exact xtx_row_17_col_22 h r
  · exact xtx_row_17_col_23 h r
end ZPN5214
