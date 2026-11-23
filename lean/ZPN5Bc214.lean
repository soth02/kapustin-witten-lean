import ZPNImporter209
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
namespace ZPN5214
noncomputable def row_bc_15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (1/1:ℝ) * r^2
  | 20 => (-1/1:ℝ) * r^2
  | _ => 0
noncomputable def row_bc_16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (-1/1:ℝ) * r^2
  | 14 => (-4/1:ℝ) * h^2 + (-1/1:ℝ) * r^2
  | _ => 0
noncomputable def row_bc_22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (-1/1:ℝ) * r^2
  | 8 => (4/1:ℝ) * h^2 + (1/1:ℝ) * r^2
  | _ => 0
noncomputable def row_bc_14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (1/1:ℝ) * r^2
  | 16 => (-4/1:ℝ) * h^2 + (-1/1:ℝ) * r^2
  | _ => 0
noncomputable def row_bc_17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (4/1:ℝ) * h^2 + (1/1:ℝ) * r^2
  | 18 => (1/1:ℝ) * r^2
  | _ => 0
noncomputable def row_bc_8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ) * r^2
  | 22 => (4/1:ℝ) * h^2 + (1/1:ℝ) * r^2
  | _ => 0
noncomputable def row_bc_13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 17 => (4/1:ℝ) * h^2 + (1/1:ℝ) * r^2
  | 18 => (1/1:ℝ) * r^2
  | _ => 0
theorem bc_row_15_col_0 (h r : ℝ) : ZPN209.bc h r 15 (0 : Fin 24) = row_bc_15 h r 0 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_1 (h r : ℝ) : ZPN209.bc h r 15 (1 : Fin 24) = row_bc_15 h r 1 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_2 (h r : ℝ) : ZPN209.bc h r 15 (2 : Fin 24) = row_bc_15 h r 2 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_3 (h r : ℝ) : ZPN209.bc h r 15 (3 : Fin 24) = row_bc_15 h r 3 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_4 (h r : ℝ) : ZPN209.bc h r 15 (4 : Fin 24) = row_bc_15 h r 4 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_5 (h r : ℝ) : ZPN209.bc h r 15 (5 : Fin 24) = row_bc_15 h r 5 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_6 (h r : ℝ) : ZPN209.bc h r 15 (6 : Fin 24) = row_bc_15 h r 6 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_7 (h r : ℝ) : ZPN209.bc h r 15 (7 : Fin 24) = row_bc_15 h r 7 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_8 (h r : ℝ) : ZPN209.bc h r 15 (8 : Fin 24) = row_bc_15 h r 8 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_9 (h r : ℝ) : ZPN209.bc h r 15 (9 : Fin 24) = row_bc_15 h r 9 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_10 (h r : ℝ) : ZPN209.bc h r 15 (10 : Fin 24) = row_bc_15 h r 10 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_11 (h r : ℝ) : ZPN209.bc h r 15 (11 : Fin 24) = row_bc_15 h r 11 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_12 (h r : ℝ) : ZPN209.bc h r 15 (12 : Fin 24) = row_bc_15 h r 12 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_13 (h r : ℝ) : ZPN209.bc h r 15 (13 : Fin 24) = row_bc_15 h r 13 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_14 (h r : ℝ) : ZPN209.bc h r 15 (14 : Fin 24) = row_bc_15 h r 14 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_15 (h r : ℝ) : ZPN209.bc h r 15 (15 : Fin 24) = row_bc_15 h r 15 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_16 (h r : ℝ) : ZPN209.bc h r 15 (16 : Fin 24) = row_bc_15 h r 16 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_17 (h r : ℝ) : ZPN209.bc h r 15 (17 : Fin 24) = row_bc_15 h r 17 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_18 (h r : ℝ) : ZPN209.bc h r 15 (18 : Fin 24) = row_bc_15 h r 18 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_19 (h r : ℝ) : ZPN209.bc h r 15 (19 : Fin 24) = row_bc_15 h r 19 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_20 (h r : ℝ) : ZPN209.bc h r 15 (20 : Fin 24) = row_bc_15 h r 20 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_21 (h r : ℝ) : ZPN209.bc h r 15 (21 : Fin 24) = row_bc_15 h r 21 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_22 (h r : ℝ) : ZPN209.bc h r 15 (22 : Fin 24) = row_bc_15 h r 22 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15_col_23 (h r : ℝ) : ZPN209.bc h r 15 (23 : Fin 24) = row_bc_15 h r 23 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_15, ZPN209.tt_row_15]
  norm_num [row_bc_15, ZPN209.tab_tx, ZPN209.tab_tx_row15, ZPN209.tab_tt, ZPN209.tab_tt_row15, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_15 (h r : ℝ) (j : Fin 24) : ZPN209.bc h r 15 j = row_bc_15 h r j := by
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
theorem bc_row_16_col_0 (h r : ℝ) : ZPN209.bc h r 16 (0 : Fin 24) = row_bc_16 h r 0 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_1 (h r : ℝ) : ZPN209.bc h r 16 (1 : Fin 24) = row_bc_16 h r 1 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_2 (h r : ℝ) : ZPN209.bc h r 16 (2 : Fin 24) = row_bc_16 h r 2 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_3 (h r : ℝ) : ZPN209.bc h r 16 (3 : Fin 24) = row_bc_16 h r 3 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_4 (h r : ℝ) : ZPN209.bc h r 16 (4 : Fin 24) = row_bc_16 h r 4 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_5 (h r : ℝ) : ZPN209.bc h r 16 (5 : Fin 24) = row_bc_16 h r 5 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_6 (h r : ℝ) : ZPN209.bc h r 16 (6 : Fin 24) = row_bc_16 h r 6 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_7 (h r : ℝ) : ZPN209.bc h r 16 (7 : Fin 24) = row_bc_16 h r 7 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_8 (h r : ℝ) : ZPN209.bc h r 16 (8 : Fin 24) = row_bc_16 h r 8 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_9 (h r : ℝ) : ZPN209.bc h r 16 (9 : Fin 24) = row_bc_16 h r 9 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_10 (h r : ℝ) : ZPN209.bc h r 16 (10 : Fin 24) = row_bc_16 h r 10 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_11 (h r : ℝ) : ZPN209.bc h r 16 (11 : Fin 24) = row_bc_16 h r 11 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_12 (h r : ℝ) : ZPN209.bc h r 16 (12 : Fin 24) = row_bc_16 h r 12 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_13 (h r : ℝ) : ZPN209.bc h r 16 (13 : Fin 24) = row_bc_16 h r 13 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_14 (h r : ℝ) : ZPN209.bc h r 16 (14 : Fin 24) = row_bc_16 h r 14 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_15 (h r : ℝ) : ZPN209.bc h r 16 (15 : Fin 24) = row_bc_16 h r 15 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_16 (h r : ℝ) : ZPN209.bc h r 16 (16 : Fin 24) = row_bc_16 h r 16 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_17 (h r : ℝ) : ZPN209.bc h r 16 (17 : Fin 24) = row_bc_16 h r 17 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_18 (h r : ℝ) : ZPN209.bc h r 16 (18 : Fin 24) = row_bc_16 h r 18 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_19 (h r : ℝ) : ZPN209.bc h r 16 (19 : Fin 24) = row_bc_16 h r 19 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_20 (h r : ℝ) : ZPN209.bc h r 16 (20 : Fin 24) = row_bc_16 h r 20 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_21 (h r : ℝ) : ZPN209.bc h r 16 (21 : Fin 24) = row_bc_16 h r 21 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_22 (h r : ℝ) : ZPN209.bc h r 16 (22 : Fin 24) = row_bc_16 h r 22 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16_col_23 (h r : ℝ) : ZPN209.bc h r 16 (23 : Fin 24) = row_bc_16 h r 23 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_16, ZPN209.tt_row_16]
  norm_num [row_bc_16, ZPN209.tab_tx, ZPN209.tab_tx_row16, ZPN209.tab_tt, ZPN209.tab_tt_row16, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_16 (h r : ℝ) (j : Fin 24) : ZPN209.bc h r 16 j = row_bc_16 h r j := by
  fin_cases j
  · exact bc_row_16_col_0 h r
  · exact bc_row_16_col_1 h r
  · exact bc_row_16_col_2 h r
  · exact bc_row_16_col_3 h r
  · exact bc_row_16_col_4 h r
  · exact bc_row_16_col_5 h r
  · exact bc_row_16_col_6 h r
  · exact bc_row_16_col_7 h r
  · exact bc_row_16_col_8 h r
  · exact bc_row_16_col_9 h r
  · exact bc_row_16_col_10 h r
  · exact bc_row_16_col_11 h r
  · exact bc_row_16_col_12 h r
  · exact bc_row_16_col_13 h r
  · exact bc_row_16_col_14 h r
  · exact bc_row_16_col_15 h r
  · exact bc_row_16_col_16 h r
  · exact bc_row_16_col_17 h r
  · exact bc_row_16_col_18 h r
  · exact bc_row_16_col_19 h r
  · exact bc_row_16_col_20 h r
  · exact bc_row_16_col_21 h r
  · exact bc_row_16_col_22 h r
  · exact bc_row_16_col_23 h r
theorem bc_row_22_col_0 (h r : ℝ) : ZPN209.bc h r 22 (0 : Fin 24) = row_bc_22 h r 0 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_1 (h r : ℝ) : ZPN209.bc h r 22 (1 : Fin 24) = row_bc_22 h r 1 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_2 (h r : ℝ) : ZPN209.bc h r 22 (2 : Fin 24) = row_bc_22 h r 2 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_3 (h r : ℝ) : ZPN209.bc h r 22 (3 : Fin 24) = row_bc_22 h r 3 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_4 (h r : ℝ) : ZPN209.bc h r 22 (4 : Fin 24) = row_bc_22 h r 4 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_5 (h r : ℝ) : ZPN209.bc h r 22 (5 : Fin 24) = row_bc_22 h r 5 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_6 (h r : ℝ) : ZPN209.bc h r 22 (6 : Fin 24) = row_bc_22 h r 6 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_7 (h r : ℝ) : ZPN209.bc h r 22 (7 : Fin 24) = row_bc_22 h r 7 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_8 (h r : ℝ) : ZPN209.bc h r 22 (8 : Fin 24) = row_bc_22 h r 8 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_9 (h r : ℝ) : ZPN209.bc h r 22 (9 : Fin 24) = row_bc_22 h r 9 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_10 (h r : ℝ) : ZPN209.bc h r 22 (10 : Fin 24) = row_bc_22 h r 10 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_11 (h r : ℝ) : ZPN209.bc h r 22 (11 : Fin 24) = row_bc_22 h r 11 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_12 (h r : ℝ) : ZPN209.bc h r 22 (12 : Fin 24) = row_bc_22 h r 12 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_13 (h r : ℝ) : ZPN209.bc h r 22 (13 : Fin 24) = row_bc_22 h r 13 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_14 (h r : ℝ) : ZPN209.bc h r 22 (14 : Fin 24) = row_bc_22 h r 14 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_15 (h r : ℝ) : ZPN209.bc h r 22 (15 : Fin 24) = row_bc_22 h r 15 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_16 (h r : ℝ) : ZPN209.bc h r 22 (16 : Fin 24) = row_bc_22 h r 16 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_17 (h r : ℝ) : ZPN209.bc h r 22 (17 : Fin 24) = row_bc_22 h r 17 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_18 (h r : ℝ) : ZPN209.bc h r 22 (18 : Fin 24) = row_bc_22 h r 18 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_19 (h r : ℝ) : ZPN209.bc h r 22 (19 : Fin 24) = row_bc_22 h r 19 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_20 (h r : ℝ) : ZPN209.bc h r 22 (20 : Fin 24) = row_bc_22 h r 20 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_21 (h r : ℝ) : ZPN209.bc h r 22 (21 : Fin 24) = row_bc_22 h r 21 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_22 (h r : ℝ) : ZPN209.bc h r 22 (22 : Fin 24) = row_bc_22 h r 22 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22_col_23 (h r : ℝ) : ZPN209.bc h r 22 (23 : Fin 24) = row_bc_22 h r 23 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_22, ZPN209.tt_row_22]
  norm_num [row_bc_22, ZPN209.tab_tx, ZPN209.tab_tx_row22, ZPN209.tab_tt, ZPN209.tab_tt_row22, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_22 (h r : ℝ) (j : Fin 24) : ZPN209.bc h r 22 j = row_bc_22 h r j := by
  fin_cases j
  · exact bc_row_22_col_0 h r
  · exact bc_row_22_col_1 h r
  · exact bc_row_22_col_2 h r
  · exact bc_row_22_col_3 h r
  · exact bc_row_22_col_4 h r
  · exact bc_row_22_col_5 h r
  · exact bc_row_22_col_6 h r
  · exact bc_row_22_col_7 h r
  · exact bc_row_22_col_8 h r
  · exact bc_row_22_col_9 h r
  · exact bc_row_22_col_10 h r
  · exact bc_row_22_col_11 h r
  · exact bc_row_22_col_12 h r
  · exact bc_row_22_col_13 h r
  · exact bc_row_22_col_14 h r
  · exact bc_row_22_col_15 h r
  · exact bc_row_22_col_16 h r
  · exact bc_row_22_col_17 h r
  · exact bc_row_22_col_18 h r
  · exact bc_row_22_col_19 h r
  · exact bc_row_22_col_20 h r
  · exact bc_row_22_col_21 h r
  · exact bc_row_22_col_22 h r
  · exact bc_row_22_col_23 h r
theorem bc_row_14_col_0 (h r : ℝ) : ZPN209.bc h r 14 (0 : Fin 24) = row_bc_14 h r 0 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_1 (h r : ℝ) : ZPN209.bc h r 14 (1 : Fin 24) = row_bc_14 h r 1 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_2 (h r : ℝ) : ZPN209.bc h r 14 (2 : Fin 24) = row_bc_14 h r 2 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_3 (h r : ℝ) : ZPN209.bc h r 14 (3 : Fin 24) = row_bc_14 h r 3 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_4 (h r : ℝ) : ZPN209.bc h r 14 (4 : Fin 24) = row_bc_14 h r 4 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_5 (h r : ℝ) : ZPN209.bc h r 14 (5 : Fin 24) = row_bc_14 h r 5 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_6 (h r : ℝ) : ZPN209.bc h r 14 (6 : Fin 24) = row_bc_14 h r 6 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_7 (h r : ℝ) : ZPN209.bc h r 14 (7 : Fin 24) = row_bc_14 h r 7 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_8 (h r : ℝ) : ZPN209.bc h r 14 (8 : Fin 24) = row_bc_14 h r 8 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_9 (h r : ℝ) : ZPN209.bc h r 14 (9 : Fin 24) = row_bc_14 h r 9 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_10 (h r : ℝ) : ZPN209.bc h r 14 (10 : Fin 24) = row_bc_14 h r 10 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_11 (h r : ℝ) : ZPN209.bc h r 14 (11 : Fin 24) = row_bc_14 h r 11 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_12 (h r : ℝ) : ZPN209.bc h r 14 (12 : Fin 24) = row_bc_14 h r 12 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_13 (h r : ℝ) : ZPN209.bc h r 14 (13 : Fin 24) = row_bc_14 h r 13 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_14 (h r : ℝ) : ZPN209.bc h r 14 (14 : Fin 24) = row_bc_14 h r 14 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_15 (h r : ℝ) : ZPN209.bc h r 14 (15 : Fin 24) = row_bc_14 h r 15 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_16 (h r : ℝ) : ZPN209.bc h r 14 (16 : Fin 24) = row_bc_14 h r 16 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_17 (h r : ℝ) : ZPN209.bc h r 14 (17 : Fin 24) = row_bc_14 h r 17 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_18 (h r : ℝ) : ZPN209.bc h r 14 (18 : Fin 24) = row_bc_14 h r 18 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_19 (h r : ℝ) : ZPN209.bc h r 14 (19 : Fin 24) = row_bc_14 h r 19 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_20 (h r : ℝ) : ZPN209.bc h r 14 (20 : Fin 24) = row_bc_14 h r 20 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_21 (h r : ℝ) : ZPN209.bc h r 14 (21 : Fin 24) = row_bc_14 h r 21 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_22 (h r : ℝ) : ZPN209.bc h r 14 (22 : Fin 24) = row_bc_14 h r 22 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14_col_23 (h r : ℝ) : ZPN209.bc h r 14 (23 : Fin 24) = row_bc_14 h r 23 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_14, ZPN209.tt_row_14]
  norm_num [row_bc_14, ZPN209.tab_tx, ZPN209.tab_tx_row14, ZPN209.tab_tt, ZPN209.tab_tt_row14, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_14 (h r : ℝ) (j : Fin 24) : ZPN209.bc h r 14 j = row_bc_14 h r j := by
  fin_cases j
  · exact bc_row_14_col_0 h r
  · exact bc_row_14_col_1 h r
  · exact bc_row_14_col_2 h r
  · exact bc_row_14_col_3 h r
  · exact bc_row_14_col_4 h r
  · exact bc_row_14_col_5 h r
  · exact bc_row_14_col_6 h r
  · exact bc_row_14_col_7 h r
  · exact bc_row_14_col_8 h r
  · exact bc_row_14_col_9 h r
  · exact bc_row_14_col_10 h r
  · exact bc_row_14_col_11 h r
  · exact bc_row_14_col_12 h r
  · exact bc_row_14_col_13 h r
  · exact bc_row_14_col_14 h r
  · exact bc_row_14_col_15 h r
  · exact bc_row_14_col_16 h r
  · exact bc_row_14_col_17 h r
  · exact bc_row_14_col_18 h r
  · exact bc_row_14_col_19 h r
  · exact bc_row_14_col_20 h r
  · exact bc_row_14_col_21 h r
  · exact bc_row_14_col_22 h r
  · exact bc_row_14_col_23 h r
theorem bc_row_17_col_0 (h r : ℝ) : ZPN209.bc h r 17 (0 : Fin 24) = row_bc_17 h r 0 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_1 (h r : ℝ) : ZPN209.bc h r 17 (1 : Fin 24) = row_bc_17 h r 1 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_2 (h r : ℝ) : ZPN209.bc h r 17 (2 : Fin 24) = row_bc_17 h r 2 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_3 (h r : ℝ) : ZPN209.bc h r 17 (3 : Fin 24) = row_bc_17 h r 3 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_4 (h r : ℝ) : ZPN209.bc h r 17 (4 : Fin 24) = row_bc_17 h r 4 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_5 (h r : ℝ) : ZPN209.bc h r 17 (5 : Fin 24) = row_bc_17 h r 5 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_6 (h r : ℝ) : ZPN209.bc h r 17 (6 : Fin 24) = row_bc_17 h r 6 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_7 (h r : ℝ) : ZPN209.bc h r 17 (7 : Fin 24) = row_bc_17 h r 7 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_8 (h r : ℝ) : ZPN209.bc h r 17 (8 : Fin 24) = row_bc_17 h r 8 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_9 (h r : ℝ) : ZPN209.bc h r 17 (9 : Fin 24) = row_bc_17 h r 9 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_10 (h r : ℝ) : ZPN209.bc h r 17 (10 : Fin 24) = row_bc_17 h r 10 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_11 (h r : ℝ) : ZPN209.bc h r 17 (11 : Fin 24) = row_bc_17 h r 11 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_12 (h r : ℝ) : ZPN209.bc h r 17 (12 : Fin 24) = row_bc_17 h r 12 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_13 (h r : ℝ) : ZPN209.bc h r 17 (13 : Fin 24) = row_bc_17 h r 13 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_14 (h r : ℝ) : ZPN209.bc h r 17 (14 : Fin 24) = row_bc_17 h r 14 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_15 (h r : ℝ) : ZPN209.bc h r 17 (15 : Fin 24) = row_bc_17 h r 15 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_16 (h r : ℝ) : ZPN209.bc h r 17 (16 : Fin 24) = row_bc_17 h r 16 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_17 (h r : ℝ) : ZPN209.bc h r 17 (17 : Fin 24) = row_bc_17 h r 17 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_18 (h r : ℝ) : ZPN209.bc h r 17 (18 : Fin 24) = row_bc_17 h r 18 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_19 (h r : ℝ) : ZPN209.bc h r 17 (19 : Fin 24) = row_bc_17 h r 19 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_20 (h r : ℝ) : ZPN209.bc h r 17 (20 : Fin 24) = row_bc_17 h r 20 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_21 (h r : ℝ) : ZPN209.bc h r 17 (21 : Fin 24) = row_bc_17 h r 21 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_22 (h r : ℝ) : ZPN209.bc h r 17 (22 : Fin 24) = row_bc_17 h r 22 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17_col_23 (h r : ℝ) : ZPN209.bc h r 17 (23 : Fin 24) = row_bc_17 h r 23 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_17, ZPN209.tt_row_17]
  norm_num [row_bc_17, ZPN209.tab_tx, ZPN209.tab_tx_row17, ZPN209.tab_tt, ZPN209.tab_tt_row17, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_17 (h r : ℝ) (j : Fin 24) : ZPN209.bc h r 17 j = row_bc_17 h r j := by
  fin_cases j
  · exact bc_row_17_col_0 h r
  · exact bc_row_17_col_1 h r
  · exact bc_row_17_col_2 h r
  · exact bc_row_17_col_3 h r
  · exact bc_row_17_col_4 h r
  · exact bc_row_17_col_5 h r
  · exact bc_row_17_col_6 h r
  · exact bc_row_17_col_7 h r
  · exact bc_row_17_col_8 h r
  · exact bc_row_17_col_9 h r
  · exact bc_row_17_col_10 h r
  · exact bc_row_17_col_11 h r
  · exact bc_row_17_col_12 h r
  · exact bc_row_17_col_13 h r
  · exact bc_row_17_col_14 h r
  · exact bc_row_17_col_15 h r
  · exact bc_row_17_col_16 h r
  · exact bc_row_17_col_17 h r
  · exact bc_row_17_col_18 h r
  · exact bc_row_17_col_19 h r
  · exact bc_row_17_col_20 h r
  · exact bc_row_17_col_21 h r
  · exact bc_row_17_col_22 h r
  · exact bc_row_17_col_23 h r
theorem bc_row_8_col_0 (h r : ℝ) : ZPN209.bc h r 8 (0 : Fin 24) = row_bc_8 h r 0 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_1 (h r : ℝ) : ZPN209.bc h r 8 (1 : Fin 24) = row_bc_8 h r 1 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_2 (h r : ℝ) : ZPN209.bc h r 8 (2 : Fin 24) = row_bc_8 h r 2 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_3 (h r : ℝ) : ZPN209.bc h r 8 (3 : Fin 24) = row_bc_8 h r 3 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_4 (h r : ℝ) : ZPN209.bc h r 8 (4 : Fin 24) = row_bc_8 h r 4 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_5 (h r : ℝ) : ZPN209.bc h r 8 (5 : Fin 24) = row_bc_8 h r 5 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_6 (h r : ℝ) : ZPN209.bc h r 8 (6 : Fin 24) = row_bc_8 h r 6 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_7 (h r : ℝ) : ZPN209.bc h r 8 (7 : Fin 24) = row_bc_8 h r 7 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_8 (h r : ℝ) : ZPN209.bc h r 8 (8 : Fin 24) = row_bc_8 h r 8 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_9 (h r : ℝ) : ZPN209.bc h r 8 (9 : Fin 24) = row_bc_8 h r 9 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_10 (h r : ℝ) : ZPN209.bc h r 8 (10 : Fin 24) = row_bc_8 h r 10 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_11 (h r : ℝ) : ZPN209.bc h r 8 (11 : Fin 24) = row_bc_8 h r 11 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_12 (h r : ℝ) : ZPN209.bc h r 8 (12 : Fin 24) = row_bc_8 h r 12 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_13 (h r : ℝ) : ZPN209.bc h r 8 (13 : Fin 24) = row_bc_8 h r 13 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_14 (h r : ℝ) : ZPN209.bc h r 8 (14 : Fin 24) = row_bc_8 h r 14 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_15 (h r : ℝ) : ZPN209.bc h r 8 (15 : Fin 24) = row_bc_8 h r 15 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_16 (h r : ℝ) : ZPN209.bc h r 8 (16 : Fin 24) = row_bc_8 h r 16 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_17 (h r : ℝ) : ZPN209.bc h r 8 (17 : Fin 24) = row_bc_8 h r 17 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_18 (h r : ℝ) : ZPN209.bc h r 8 (18 : Fin 24) = row_bc_8 h r 18 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_19 (h r : ℝ) : ZPN209.bc h r 8 (19 : Fin 24) = row_bc_8 h r 19 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_20 (h r : ℝ) : ZPN209.bc h r 8 (20 : Fin 24) = row_bc_8 h r 20 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_21 (h r : ℝ) : ZPN209.bc h r 8 (21 : Fin 24) = row_bc_8 h r 21 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_22 (h r : ℝ) : ZPN209.bc h r 8 (22 : Fin 24) = row_bc_8 h r 22 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8_col_23 (h r : ℝ) : ZPN209.bc h r 8 (23 : Fin 24) = row_bc_8 h r 23 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_8, ZPN209.tt_row_8]
  norm_num [row_bc_8, ZPN209.tab_tx, ZPN209.tab_tx_row8, ZPN209.tab_tt, ZPN209.tab_tt_row8, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_8 (h r : ℝ) (j : Fin 24) : ZPN209.bc h r 8 j = row_bc_8 h r j := by
  fin_cases j
  · exact bc_row_8_col_0 h r
  · exact bc_row_8_col_1 h r
  · exact bc_row_8_col_2 h r
  · exact bc_row_8_col_3 h r
  · exact bc_row_8_col_4 h r
  · exact bc_row_8_col_5 h r
  · exact bc_row_8_col_6 h r
  · exact bc_row_8_col_7 h r
  · exact bc_row_8_col_8 h r
  · exact bc_row_8_col_9 h r
  · exact bc_row_8_col_10 h r
  · exact bc_row_8_col_11 h r
  · exact bc_row_8_col_12 h r
  · exact bc_row_8_col_13 h r
  · exact bc_row_8_col_14 h r
  · exact bc_row_8_col_15 h r
  · exact bc_row_8_col_16 h r
  · exact bc_row_8_col_17 h r
  · exact bc_row_8_col_18 h r
  · exact bc_row_8_col_19 h r
  · exact bc_row_8_col_20 h r
  · exact bc_row_8_col_21 h r
  · exact bc_row_8_col_22 h r
  · exact bc_row_8_col_23 h r
theorem bc_row_13_col_0 (h r : ℝ) : ZPN209.bc h r 13 (0 : Fin 24) = row_bc_13 h r 0 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_1 (h r : ℝ) : ZPN209.bc h r 13 (1 : Fin 24) = row_bc_13 h r 1 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_2 (h r : ℝ) : ZPN209.bc h r 13 (2 : Fin 24) = row_bc_13 h r 2 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_3 (h r : ℝ) : ZPN209.bc h r 13 (3 : Fin 24) = row_bc_13 h r 3 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_4 (h r : ℝ) : ZPN209.bc h r 13 (4 : Fin 24) = row_bc_13 h r 4 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_5 (h r : ℝ) : ZPN209.bc h r 13 (5 : Fin 24) = row_bc_13 h r 5 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_6 (h r : ℝ) : ZPN209.bc h r 13 (6 : Fin 24) = row_bc_13 h r 6 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_7 (h r : ℝ) : ZPN209.bc h r 13 (7 : Fin 24) = row_bc_13 h r 7 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_8 (h r : ℝ) : ZPN209.bc h r 13 (8 : Fin 24) = row_bc_13 h r 8 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_9 (h r : ℝ) : ZPN209.bc h r 13 (9 : Fin 24) = row_bc_13 h r 9 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_10 (h r : ℝ) : ZPN209.bc h r 13 (10 : Fin 24) = row_bc_13 h r 10 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_11 (h r : ℝ) : ZPN209.bc h r 13 (11 : Fin 24) = row_bc_13 h r 11 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_12 (h r : ℝ) : ZPN209.bc h r 13 (12 : Fin 24) = row_bc_13 h r 12 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_13 (h r : ℝ) : ZPN209.bc h r 13 (13 : Fin 24) = row_bc_13 h r 13 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_14 (h r : ℝ) : ZPN209.bc h r 13 (14 : Fin 24) = row_bc_13 h r 14 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_15 (h r : ℝ) : ZPN209.bc h r 13 (15 : Fin 24) = row_bc_13 h r 15 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_16 (h r : ℝ) : ZPN209.bc h r 13 (16 : Fin 24) = row_bc_13 h r 16 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_17 (h r : ℝ) : ZPN209.bc h r 13 (17 : Fin 24) = row_bc_13 h r 17 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_18 (h r : ℝ) : ZPN209.bc h r 13 (18 : Fin 24) = row_bc_13 h r 18 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_19 (h r : ℝ) : ZPN209.bc h r 13 (19 : Fin 24) = row_bc_13 h r 19 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_20 (h r : ℝ) : ZPN209.bc h r 13 (20 : Fin 24) = row_bc_13 h r 20 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_21 (h r : ℝ) : ZPN209.bc h r 13 (21 : Fin 24) = row_bc_13 h r 21 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_22 (h r : ℝ) : ZPN209.bc h r 13 (22 : Fin 24) = row_bc_13 h r 22 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13_col_23 (h r : ℝ) : ZPN209.bc h r 13 (23 : Fin 24) = row_bc_13 h r 23 := by
  simp only [ZPN209.bc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply, ZPN209.sum24, ZPN209.tx_row_13, ZPN209.tt_row_13]
  norm_num [row_bc_13, ZPN209.tab_tx, ZPN209.tab_tx_row13, ZPN209.tab_tt, ZPN209.tab_tt_row13, KWCPhys363.p, KWCPhys363.q, ZPN209.bs, ZPN209.cs, ZPN209.qb, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem bc_row_13 (h r : ℝ) (j : Fin 24) : ZPN209.bc h r 13 j = row_bc_13 h r j := by
  fin_cases j
  · exact bc_row_13_col_0 h r
  · exact bc_row_13_col_1 h r
  · exact bc_row_13_col_2 h r
  · exact bc_row_13_col_3 h r
  · exact bc_row_13_col_4 h r
  · exact bc_row_13_col_5 h r
  · exact bc_row_13_col_6 h r
  · exact bc_row_13_col_7 h r
  · exact bc_row_13_col_8 h r
  · exact bc_row_13_col_9 h r
  · exact bc_row_13_col_10 h r
  · exact bc_row_13_col_11 h r
  · exact bc_row_13_col_12 h r
  · exact bc_row_13_col_13 h r
  · exact bc_row_13_col_14 h r
  · exact bc_row_13_col_15 h r
  · exact bc_row_13_col_16 h r
  · exact bc_row_13_col_17 h r
  · exact bc_row_13_col_18 h r
  · exact bc_row_13_col_19 h r
  · exact bc_row_13_col_20 h r
  · exact bc_row_13_col_21 h r
  · exact bc_row_13_col_22 h r
  · exact bc_row_13_col_23 h r
end ZPN5214
