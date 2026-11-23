import CPhysLiteralSignedPotentialQuadratic223

import CPhysMeridianQuarticNormalForm237

import Cert074

import CPhysFrame007

import CPhysLiteralPoleTtTable196

import CPhysLiteralMeridianLTable196

import CPhysZeroSparseXYTables171

import CPhysZeroSparseTangentialTable171

import Mathlib.Tactic.FinCases

set_option autoImplicit false

open KWCPhys363

open scoped Matrix BigOperators

namespace CPhysLow074Mode3Rows10_11Clearing240

open CPhysOutputHermitianSymmetries134 (lift)

theorem sum24 {α : Type*} [AddCommMonoid α] (f : Fin 24 → α) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  simp [Fin.sum_univ_succ, add_assoc]

noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf

noncomputable def Tt : Mat24 := kr Kmat2 adT

open CPhysOutputHermitianSymmetries134 (lift_conjTranspose lift_neg lift_add lift_smul)

theorem real_pow_re (x : ℝ) (n : ℕ) : ((x : ℂ)^n).re = x^n := by
  rw [← Complex.ofReal_pow]
  rfl

theorem real_pow_im (x : ℝ) (n : ℕ) : ((x : ℂ)^n).im = 0 := by
  rw [← Complex.ofReal_pow]
  rfl

noncomputable def T : Mat24 := Tx + Tt

noncomputable def TT : Mat24 := T * T

noncomputable def C4 : Mat24 := T + TT

noncomputable def TTt : Mat24 := T * Tt

noncomputable def TtT : Mat24 := Tt * T

noncomputable def mix : Mat24 := TTt + TtT

noncomputable def C2a : Mat24 := (4 : ℝ) • Tx

noncomputable def C2b : Mat24 := (4 : ℝ) • mix

noncomputable def C2 : Mat24 := C2a + C2b

noncomputable def YL : Mat24 := Y * L

noncomputable def XTx : Mat24 := X * Tx

noncomputable def XTt : Mat24 := X * Tt

noncomputable def LTx : Mat24 := L * Tx

noncomputable def TxL : Mat24 := Tx * L

noncomputable def comm : Mat24 := LTx - TxL

noncomputable def Ycomm : Mat24 := Y * comm

noncomputable def C1a : Mat24 := (-((16 / 3)) : ℝ) • YL

noncomputable def C1b : Mat24 := ((8 / 3) : ℝ) • XTx

noncomputable def C1c : Mat24 := ((16 / 3) : ℝ) • XTt

noncomputable def C1d : Mat24 := ((8 / 3) : ℝ) • Ycomm

noncomputable def C1ab : Mat24 := C1a + C1b

noncomputable def C1abc : Mat24 := C1ab - C1c

noncomputable def C1 : Mat24 := C1abc + C1d

noncomputable def XY : Mat24 := X * Y

noncomputable def XYL : Mat24 := XY * L

noncomputable def TtTt : Mat24 := Tt * Tt

noncomputable def C0a : Mat24 := ((16 / 3) : ℝ) • Tt

noncomputable def C0b : Mat24 := ((16 / 3) : ℝ) • XYL

noncomputable def C0c : Mat24 := (16 : ℝ) • TtTt

noncomputable def C0ab : Mat24 := C0a - C0b

noncomputable def C0 : Mat24 := C0ab + C0c

theorem Tx_row10 (c : Fin 24) : Tx 10 c = (if c = 15 then (1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases c <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row10 (c : Fin 24) : Tt 10 c = (if c = 20 then (-1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row10]
  fin_cases c <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row10 (c : Fin 24) : T 10 c = (if c = 15 then (1 : ℝ) else 0) + (if c = 20 then (-1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [T, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tt_row10, Tx_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row15 (c : Fin 24) : Tx 15 c = (if c = 10 then (1 : ℝ) else 0) + (if c = 20 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases c <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row15 (c : Fin 24) : Tt 15 c = 0 := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row15]
  fin_cases c <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row15 (c : Fin 24) : T 15 c = (if c = 10 then (1 : ℝ) else 0) + (if c = 20 then (-1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [T, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tx_row15, Tt_row15, Tx_row10, Tt_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row20 (c : Fin 24) : Tx 20 c = (if c = 15 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases c <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row20 (c : Fin 24) : Tt 20 c = (if c = 10 then (-1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row20]
  fin_cases c <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row20 (c : Fin 24) : T 20 c = (if c = 10 then (-1 : ℝ) else 0) + (if c = 15 then (-1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [T, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tx_row15, Tt_row15, Tx_row20, Tx_row10, Tt_row20, Tt_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TT_row10 (c : Fin 24) : TT 10 c = (if c = 10 then (2 : ℝ) else 0) + (if c = 15 then (1 : ℝ) else 0) + (if c = 20 then (-1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [TT, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, T_row15, T_row20, T_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C4_row10 (c : Fin 24) : C4 10 c = (if c = 10 then (2 : ℝ) else 0) + (if c = 15 then (2 : ℝ) else 0) + (if c = 20 then (-2 : ℝ) else 0) := by
  fin_cases c <;> norm_num [C4, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, T_row15, TT_row10, T_row20, T_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C2a_row10 (c : Fin 24) : C2a 10 c = (if c = 15 then (4 : ℝ) else 0) := by
  fin_cases c <;> norm_num [C2a, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tx_row15, Tx_row20, Tx_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TTt_row10 (c : Fin 24) : TTt 10 c = (if c = 10 then (1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [TTt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, T_row15, Tt_row15, T_row20, T_row10, Tt_row20, Tt_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TtT_row10 (c : Fin 24) : TtT 10 c = (if c = 10 then (1 : ℝ) else 0) + (if c = 15 then (1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [TtT, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, T_row15, Tt_row15, T_row20, T_row10, Tt_row20, Tt_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mix_row10 (c : Fin 24) : mix 10 c = (if c = 10 then (2 : ℝ) else 0) + (if c = 15 then (1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [mix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, TTt_row10, TtT_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C2b_row10 (c : Fin 24) : C2b 10 c = (if c = 10 then (8 : ℝ) else 0) + (if c = 15 then (4 : ℝ) else 0) := by
  fin_cases c <;> norm_num [C2b, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, mix_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C2_row10 (c : Fin 24) : C2 10 c = (if c = 10 then (8 : ℝ) else 0) + (if c = 15 then (8 : ℝ) else 0) := by
  fin_cases c <;> norm_num [C2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, C2b_row10, C2a_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row10 (c : Fin 24) : Y 10 c = (if c = 4 then (1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases c <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row4 (c : Fin 24) : L 4 c = (if c = 5 then (-1 : ℝ) else 0) := by
  change L ⟨4, by omega⟩ c = _
  rw [CPhysLiteralMeridianLTable196.row_4]
  fin_cases c <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem YL_row10 (c : Fin 24) : YL 10 c = (if c = 5 then (-1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [YL, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Y_row10, L_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C1a_row10 (c : Fin 24) : C1a 10 c = (if c = 5 then ((16 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C1a, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, YL_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row10 (c : Fin 24) : X 10 c = (if c = 1 then (1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases c <;> norm_num [CPhysZeroSparseXYTables171.tabXR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row1 (c : Fin 24) : Tx 1 c = (if c = 6 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases c <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XTx_row10 (c : Fin 24) : XTx 10 c = (if c = 6 then (-1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [XTx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tx_row15, X_row10, Tx_row20, Tx_row1, Tx_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C1b_row10 (c : Fin 24) : C1b 10 c = (if c = 6 then ((-8 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C1b, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, XTx_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C1ab_row10 (c : Fin 24) : C1ab 10 c = (if c = 5 then ((16 / 3) : ℝ) else 0) + (if c = 6 then ((-8 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C1ab, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, C1a_row10, C1b_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row1 (c : Fin 24) : Tt 1 c = (if c = 5 then (-1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row01]
  fin_cases c <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XTt_row10 (c : Fin 24) : XTt 10 c = (if c = 5 then (-1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [XTt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tt_row15, X_row10, Tt_row10, Tt_row20, Tt_row1, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C1c_row10 (c : Fin 24) : C1c 10 c = (if c = 5 then ((-16 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C1c, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, XTt_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C1abc_row10 (c : Fin 24) : C1abc 10 c = (if c = 5 then ((32 / 3) : ℝ) else 0) + (if c = 6 then ((-8 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C1abc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, C1c_row10, C1ab_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row5 (c : Fin 24) : Tx 5 c = (if c = 6 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases c <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem LTx_row4 (c : Fin 24) : LTx 4 c = (if c = 6 then (1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [LTx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tx_row15, Tx_row5, Tx_row20, Tx_row1, Tx_row10, L_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row4 (c : Fin 24) : Tx 4 c = (if c = 21 then (1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases c <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row21 (c : Fin 24) : L 21 c = 0 := by
  change L ⟨21, by omega⟩ c = _
  rw [CPhysLiteralMeridianLTable196.row_21]
  fin_cases c <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TxL_row4 (c : Fin 24) : TxL 4 c = 0 := by
  fin_cases c <;> norm_num [TxL, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tx_row15, L_row21, Tx_row5, Tx_row20, Tx_row1, Tx_row10, Tx_row4, L_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem comm_row4 (c : Fin 24) : comm 4 c = (if c = 6 then (1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [comm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, LTx_row4, TxL_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Ycomm_row10 (c : Fin 24) : Ycomm 10 c = (if c = 6 then (1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [Ycomm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Y_row10, comm_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C1d_row10 (c : Fin 24) : C1d 10 c = (if c = 6 then ((8 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C1d, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Ycomm_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C1_row10 (c : Fin 24) : C1 10 c = (if c = 5 then ((32 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C1, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, C1d_row10, C1abc_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C0a_row10 (c : Fin 24) : C0a 10 c = (if c = 20 then ((-16 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C0a, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tt_row15, Tt_row10, Tt_row20, Tt_row1, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row1 (c : Fin 24) : Y 1 c = (if c = 19 then (-1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases c <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XY_row10 (c : Fin 24) : XY 10 c = (if c = 19 then (-1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [XY, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Y_row1, Y_row10, X_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row19 (c : Fin 24) : L 19 c = (if c = 20 then (-1 : ℝ) else 0) := by
  change L ⟨19, by omega⟩ c = _
  rw [CPhysLiteralMeridianLTable196.row_19]
  fin_cases c <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XYL_row10 (c : Fin 24) : XYL 10 c = (if c = 20 then (1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [XYL, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, L_row19, L_row21, XY_row10, L_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C0b_row10 (c : Fin 24) : C0b 10 c = (if c = 20 then ((16 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C0b, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, XYL_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C0ab_row10 (c : Fin 24) : C0ab 10 c = (if c = 20 then ((-32 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C0ab, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, C0b_row10, C0a_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TtTt_row10 (c : Fin 24) : TtTt 10 c = (if c = 10 then (1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [TtTt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tt_row15, Tt_row10, Tt_row20, Tt_row1, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C0c_row10 (c : Fin 24) : C0c 10 c = (if c = 10 then (16 : ℝ) else 0) := by
  fin_cases c <;> norm_num [C0c, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, TtTt_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C0_row10 (c : Fin 24) : C0 10 c = (if c = 10 then (16 : ℝ) else 0) + (if c = 20 then ((-32 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C0, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, C0ab_row10, C0c_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row11 (c : Fin 24) : Tx 11 c = (if c = 12 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases c <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row11 (c : Fin 24) : Tt 11 c = (if c = 19 then (1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row11]
  fin_cases c <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row11 (c : Fin 24) : T 11 c = (if c = 12 then (-1 : ℝ) else 0) + (if c = 19 then (1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [T, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tx_row15, Tt_row15, Tt_row10, Tx_row5, Tx_row11, Tx_row20, Tt_row11, Tt_row20, Tx_row1, Tx_row10, Tt_row1, Tx_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row12 (c : Fin 24) : Tx 12 c = (if c = 11 then (-1 : ℝ) else 0) + (if c = 19 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases c <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row12 (c : Fin 24) : Tt 12 c = 0 := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row12]
  fin_cases c <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row12 (c : Fin 24) : T 12 c = (if c = 11 then (-1 : ℝ) else 0) + (if c = 19 then (-1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [T, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tx_row15, Tx_row12, Tt_row12, Tt_row15, Tt_row10, Tx_row5, Tx_row11, Tx_row20, Tt_row11, Tt_row20, Tx_row1, Tx_row10, Tt_row1, Tx_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row19 (c : Fin 24) : Tx 19 c = (if c = 12 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases c <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row19 (c : Fin 24) : Tt 19 c = (if c = 11 then (1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row19]
  fin_cases c <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row19 (c : Fin 24) : T 19 c = (if c = 11 then (1 : ℝ) else 0) + (if c = 12 then (-1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [T, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tx_row15, Tx_row12, Tt_row12, Tt_row15, Tt_row10, Tx_row5, Tx_row11, Tx_row20, Tt_row11, Tt_row20, Tx_row1, Tx_row10, Tt_row1, Tx_row4, Tt_row19, Tx_row19, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TT_row11 (c : Fin 24) : TT 11 c = (if c = 11 then (2 : ℝ) else 0) + (if c = 12 then (-1 : ℝ) else 0) + (if c = 19 then (1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [TT, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, T_row12, T_row15, T_row11, T_row20, T_row19, T_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C4_row11 (c : Fin 24) : C4 11 c = (if c = 11 then (2 : ℝ) else 0) + (if c = 12 then (-2 : ℝ) else 0) + (if c = 19 then (2 : ℝ) else 0) := by
  fin_cases c <;> norm_num [C4, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, T_row12, T_row15, T_row11, TT_row11, T_row20, T_row19, TT_row10, T_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C2a_row11 (c : Fin 24) : C2a 11 c = (if c = 12 then (-4 : ℝ) else 0) := by
  fin_cases c <;> norm_num [C2a, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tx_row15, Tx_row12, Tx_row5, Tx_row11, Tx_row20, Tx_row1, Tx_row10, Tx_row4, Tx_row19, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TTt_row11 (c : Fin 24) : TTt 11 c = (if c = 11 then (1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [TTt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, T_row12, T_row15, Tt_row12, Tt_row15, Tt_row10, T_row11, Tt_row11, T_row20, Tt_row20, T_row19, Tt_row1, T_row10, Tt_row19, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TtT_row11 (c : Fin 24) : TtT 11 c = (if c = 11 then (1 : ℝ) else 0) + (if c = 12 then (-1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [TtT, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, T_row12, T_row15, Tt_row12, Tt_row15, Tt_row10, T_row11, Tt_row11, T_row20, Tt_row20, T_row19, Tt_row1, T_row10, Tt_row19, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mix_row11 (c : Fin 24) : mix 11 c = (if c = 11 then (2 : ℝ) else 0) + (if c = 12 then (-1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [mix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, TTt_row11, TtT_row11, TTt_row10, TtT_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C2b_row11 (c : Fin 24) : C2b 11 c = (if c = 11 then (8 : ℝ) else 0) + (if c = 12 then (-4 : ℝ) else 0) := by
  fin_cases c <;> norm_num [C2b, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, mix_row11, mix_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C2_row11 (c : Fin 24) : C2 11 c = (if c = 11 then (8 : ℝ) else 0) + (if c = 12 then (-8 : ℝ) else 0) := by
  fin_cases c <;> norm_num [C2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, C2a_row11, C2a_row10, C2b_row11, C2b_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row11 (c : Fin 24) : Y 11 c = (if c = 5 then (1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases c <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row5 (c : Fin 24) : L 5 c = (if c = 4 then (1 : ℝ) else 0) := by
  change L ⟨5, by omega⟩ c = _
  rw [CPhysLiteralMeridianLTable196.row_5]
  fin_cases c <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem YL_row11 (c : Fin 24) : YL 11 c = (if c = 4 then (1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [YL, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, L_row19, Y_row1, Y_row10, L_row21, L_row5, Y_row11, L_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C1a_row11 (c : Fin 24) : C1a 11 c = (if c = 4 then ((-16 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C1a, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, YL_row10, YL_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row11 (c : Fin 24) : X 11 c = (if c = 2 then (1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases c <;> norm_num [CPhysZeroSparseXYTables171.tabXR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row2 (c : Fin 24) : Tx 2 c = (if c = 21 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases c <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XTx_row11 (c : Fin 24) : XTx 11 c = (if c = 21 then (-1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [XTx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, X_row11, Tx_row15, Tx_row12, X_row10, Tx_row2, Tx_row5, Tx_row11, Tx_row20, Tx_row1, Tx_row10, Tx_row4, Tx_row19, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C1b_row11 (c : Fin 24) : C1b 11 c = (if c = 21 then ((-8 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C1b, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, XTx_row11, XTx_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C1ab_row11 (c : Fin 24) : C1ab 11 c = (if c = 4 then ((-16 / 3) : ℝ) else 0) + (if c = 21 then ((-8 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C1ab, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, C1a_row10, C1b_row11, C1b_row10, C1a_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row2 (c : Fin 24) : Tt 2 c = (if c = 4 then (1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row02]
  fin_cases c <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XTt_row11 (c : Fin 24) : XTt 11 c = (if c = 4 then (1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [XTt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, X_row11, Tt_row12, Tt_row15, X_row10, Tt_row10, Tt_row2, Tt_row11, Tt_row20, Tt_row1, Tt_row19, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C1c_row11 (c : Fin 24) : C1c 11 c = (if c = 4 then ((16 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C1c, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, XTt_row11, XTt_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C1abc_row11 (c : Fin 24) : C1abc 11 c = (if c = 4 then ((-32 / 3) : ℝ) else 0) + (if c = 21 then ((-8 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C1abc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, C1ab_row11, C1c_row10, C1ab_row10, C1c_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem LTx_row5 (c : Fin 24) : LTx 5 c = (if c = 21 then (1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [LTx, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tx_row15, Tx_row1, Tx_row10, L_row4, Tx_row19, L_row19, Tx_row12, Tx_row5, L_row5, L_row21, Tx_row2, Tx_row11, Tx_row20, Tx_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row6 (c : Fin 24) : L 6 c = 0 := by
  change L ⟨6, by omega⟩ c = _
  rw [CPhysLiteralMeridianLTable196.row_6]
  fin_cases c <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TxL_row5 (c : Fin 24) : TxL 5 c = 0 := by
  fin_cases c <;> norm_num [TxL, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tx_row15, Tx_row1, Tx_row10, L_row4, L_row6, Tx_row19, L_row19, Tx_row12, Tx_row5, L_row5, L_row21, Tx_row2, Tx_row11, Tx_row20, Tx_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem comm_row5 (c : Fin 24) : comm 5 c = (if c = 21 then (1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [comm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, LTx_row4, TxL_row4, LTx_row5, TxL_row5, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Ycomm_row11 (c : Fin 24) : Ycomm 11 c = (if c = 21 then (1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [Ycomm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, comm_row4, Y_row11, Y_row1, Y_row10, comm_row5, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C1d_row11 (c : Fin 24) : C1d 11 c = (if c = 21 then ((8 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C1d, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Ycomm_row11, Ycomm_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C1_row11 (c : Fin 24) : C1 11 c = (if c = 4 then ((-32 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C1, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, C1abc_row10, C1d_row11, C1d_row10, C1abc_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C0a_row11 (c : Fin 24) : C0a 11 c = (if c = 19 then ((16 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C0a, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tt_row12, Tt_row2, Tt_row11, Tt_row20, Tt_row15, Tt_row1, Tt_row10, Tt_row19, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row2 (c : Fin 24) : Y 2 c = (if c = 20 then (-1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases c <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XY_row11 (c : Fin 24) : XY 11 c = (if c = 20 then (-1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [XY, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Y_row2, Y_row11, Y_row1, Y_row10, X_row10, X_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row20 (c : Fin 24) : L 20 c = (if c = 19 then (1 : ℝ) else 0) := by
  change L ⟨20, by omega⟩ c = _
  rw [CPhysLiteralMeridianLTable196.row_20]
  fin_cases c <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XYL_row11 (c : Fin 24) : XYL 11 c = (if c = 19 then (-1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [XYL, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, L_row20, XY_row10, L_row4, L_row6, L_row19, L_row5, L_row21, XY_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C0b_row11 (c : Fin 24) : C0b 11 c = (if c = 19 then ((-16 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C0b, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, XYL_row11, XYL_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C0ab_row11 (c : Fin 24) : C0ab 11 c = (if c = 19 then ((32 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C0ab, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, C0b_row10, C0a_row11, C0b_row11, C0a_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TtTt_row11 (c : Fin 24) : TtTt 11 c = (if c = 11 then (1 : ℝ) else 0) := by
  fin_cases c <;> norm_num [TtTt, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, Tt_row12, Tt_row2, Tt_row11, Tt_row20, Tt_row15, Tt_row1, Tt_row10, Tt_row19, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C0c_row11 (c : Fin 24) : C0c 11 c = (if c = 11 then (16 : ℝ) else 0) := by
  fin_cases c <;> norm_num [C0c, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, TtTt_row10, TtTt_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C0_row11 (c : Fin 24) : C0 11 c = (if c = 11 then (16 : ℝ) else 0) + (if c = 19 then ((32 / 3) : ℝ) else 0) := by
  fin_cases c <;> norm_num [C0, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum24, C0c_row11, C0ab_row11, C0c_row10, C0ab_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem j_row3 (c : Fin 8) : KWCPhys363.j 3 c = (if c = 6 then (-1 : ℝ) else 0) := by
  fin_cases c
  · exact KWCPhysFrame007.j_entry3_0.trans (by norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])
  · exact KWCPhysFrame007.j_entry3_1.trans (by norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])
  · exact KWCPhysFrame007.j_entry3_2.trans (by norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])
  · exact KWCPhysFrame007.j_entry3_3.trans (by norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])
  · exact KWCPhysFrame007.j_entry3_4.trans (by norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])
  · exact KWCPhysFrame007.j_entry3_5.trans (by norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])
  · exact KWCPhysFrame007.j_entry3_6.trans (by norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])
  · exact KWCPhysFrame007.j_entry3_7.trans (by norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem slot10 : slot (10 : Fin 24) = 3 := rfl
theorem fibre10 : fibre (10 : Fin 24) = 1 := rfl

theorem G_row10 (c : Fin 24) : G 10 c = (if c = 11 then (-1 : ℝ) else 0) + (if c = 19 then (-1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 10) (slot c) * (1 : Mat3) (fibre 10) (fibre c) + L 10 c = _
  rw [slot10, fibre10, j_row3]
  fin_cases c <;> norm_num [slot, fibre, L, kr, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row10 (c : Fin 24) : L 10 c = (if c = 11 then (-1 : ℝ) else 0) := by
  change L ⟨10, by omega⟩ c = _
  rw [CPhysLiteralMeridianLTable196.row_10]
  fin_cases c <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem slot11 : slot (11 : Fin 24) = 3 := rfl
theorem fibre11 : fibre (11 : Fin 24) = 2 := rfl

theorem G_row11 (c : Fin 24) : G 11 c = (if c = 10 then (1 : ℝ) else 0) + (if c = 20 then (-1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 11) (slot c) * (1 : Mat3) (fibre 11) (fibre c) + L 11 c = _
  rw [slot11, fibre11, j_row3]
  fin_cases c <;> norm_num [slot, fibre, L, kr, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row11 (c : Fin 24) : L 11 c = (if c = 10 then (1 : ℝ) else 0) := by
  change L ⟨11, by omega⟩ c = _
  rw [CPhysLiteralMeridianLTable196.row_11]
  fin_cases c <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem j_row6 (c : Fin 8) : KWCPhys363.j 6 c = (if c = 3 then (1 : ℝ) else 0) := by
  fin_cases c
  · exact KWCPhysFrame007.j_entry6_0.trans (by norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])
  · exact KWCPhysFrame007.j_entry6_1.trans (by norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])
  · exact KWCPhysFrame007.j_entry6_2.trans (by norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])
  · exact KWCPhysFrame007.j_entry6_3.trans (by norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])
  · exact KWCPhysFrame007.j_entry6_4.trans (by norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])
  · exact KWCPhysFrame007.j_entry6_5.trans (by norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])
  · exact KWCPhysFrame007.j_entry6_6.trans (by norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])
  · exact KWCPhysFrame007.j_entry6_7.trans (by norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod])

theorem slot19 : slot (19 : Fin 24) = 6 := rfl
theorem fibre19 : fibre (19 : Fin 24) = 1 := rfl

theorem G_row19 (c : Fin 24) : G 19 c = (if c = 10 then (1 : ℝ) else 0) + (if c = 20 then (-1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 19) (slot c) * (1 : Mat3) (fibre 19) (fibre c) + L 19 c = _
  rw [slot19, fibre19, j_row6]
  fin_cases c <;> norm_num [slot, fibre, L, kr, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem slot20 : slot (20 : Fin 24) = 6 := rfl
theorem fibre20 : fibre (20 : Fin 24) = 2 := rfl

theorem G_row20 (c : Fin 24) : G 20 c = (if c = 11 then (1 : ℝ) else 0) + (if c = 19 then (1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 20) (slot c) * (1 : Mat3) (fibre 20) (fibre c) + L 20 c = _
  rw [slot20, fibre20, j_row6]
  fin_cases c <;> norm_num [slot, fibre, L, kr, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

noncomputable def mode (b : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (Complex.I * (3 : ℂ)) • 1 + lift (G + b • L)

theorem mode_skew (b : ℝ) : (mode b).conjTranspose = -mode b := by
  simp only [mode, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, lift_conjTranspose, Matrix.transpose_add,
    Matrix.transpose_smul, KWCPhysFrame007.G_skew, KWCPhysFrame007.L_skew,
    lift_neg, lift_add, lift_smul]
  norm_num
  module

noncomputable def mn : Matrix (Fin 24) (Fin 24) ℂ :=
  (3 : ℂ) • 1 - Complex.I • lift G
theorem mn_mode : mn = (-Complex.I) • mode 0 := by
  simp only [mn, mode, zero_smul, add_zero, smul_add, smul_smul]
  norm_num [← mul_assoc]
  module
theorem mn_square : mn * mn = (mode 0).conjTranspose * mode 0 := by
  rw [mn_mode, mode_skew]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.neg_mul]
  norm_num

theorem mode_row10 (b : ℝ) (c : Fin 24) : mode b 10 c =
  (if c = 10 then (Complex.I * (3 : ℂ)) else 0) + (((if c = 11 then (-1 : ℝ) else 0) + (if c = 19 then (-1 : ℝ) else 0) : ℝ) : ℂ) + (b : ℂ) * (((if c = 11 then (-1 : ℝ) else 0) : ℝ) : ℂ) := by
  fin_cases c <;> norm_num [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.one_apply, G_row10, L_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mode_row11 (b : ℝ) (c : Fin 24) : mode b 11 c =
  (if c = 11 then (Complex.I * (3 : ℂ)) else 0) + (((if c = 10 then (1 : ℝ) else 0) + (if c = 20 then (-1 : ℝ) else 0) : ℝ) : ℂ) + (b : ℂ) * (((if c = 10 then (1 : ℝ) else 0) : ℝ) : ℂ) := by
  fin_cases c <;> norm_num [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.one_apply, G_row11, L_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mode_row19 (b : ℝ) (c : Fin 24) : mode b 19 c =
  (if c = 19 then (Complex.I * (3 : ℂ)) else 0) + (((if c = 10 then (1 : ℝ) else 0) + (if c = 20 then (-1 : ℝ) else 0) : ℝ) : ℂ) + (b : ℂ) * (((if c = 20 then (-1 : ℝ) else 0) : ℝ) : ℂ) := by
  fin_cases c <;> norm_num [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.one_apply, G_row19, L_row19, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mode_row20 (b : ℝ) (c : Fin 24) : mode b 20 c =
  (if c = 20 then (Complex.I * (3 : ℂ)) else 0) + (((if c = 11 then (1 : ℝ) else 0) + (if c = 19 then (1 : ℝ) else 0) : ℝ) : ℂ) + (b : ℂ) * (((if c = 19 then (1 : ℝ) else 0) : ℝ) : ℂ) := by
  fin_cases c <;> norm_num [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.one_apply, G_row20, L_row20, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

noncomputable def gr10 (b : ℝ) (c : Fin 24) : ℝ := (if c = 10 then (11 - b * (-2) - b ^ 2 * (-1)) else 0) + (if c = 20 then (-2 - b * (2) - b ^ 2 * (0)) else 0)

noncomputable def gi10 (b : ℝ) (c : Fin 24) : ℝ := (if c = 11 then (-6 * (-1 + b * (-1))) else 0) + (if c = 19 then (-6 * (-1 + b * (0))) else 0)

theorem gram_row10 (b : ℝ) (c : Fin 24) : ((mode b).conjTranspose * mode b) 10 c = (gr10 b c : ℂ) + (gi10 b c : ℂ) * Complex.I := by
  rw [mode_skew, Matrix.neg_mul]
  simp only [Matrix.neg_apply, Matrix.mul_apply, mode_row10, sum24]
  fin_cases c <;> norm_num [gr10, gi10, mode_row10, mode_row11, mode_row19, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.ext_iff, Complex.mul_re, Complex.mul_im, real_pow_re, real_pow_im] <;> ring

noncomputable def nr10 (h r : ℝ) (c : Fin 24) : ℝ := r ^ 4 * ((if c = 10 then (2 : ℝ) else 0) + (if c = 15 then (2 : ℝ) else 0) + (if c = 20 then (-2 : ℝ) else 0)) + r ^ 2 * h ^ 2 * ((if c = 10 then (8 : ℝ) else 0) + (if c = 15 then (8 : ℝ) else 0)) + r * h ^ 3 * ((if c = 5 then ((32 / 3) : ℝ) else 0)) + h ^ 4 * ((if c = 10 then (16 : ℝ) else 0) + (if c = 20 then ((-32 / 3) : ℝ) else 0))

theorem numerator_row10 (h r : ℝ) (c : Fin 24) : ZPN209.litN h r 10 c = nr10 h r c := by
  have nw := CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r
  change ZPN209.litN h r = r ^ 4 • C4 + (r ^ 2 * h ^ 2) • C2 + (r * h ^ 3) • C1 + h ^ 4 • C0 at nw
  rw [nw]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, C4_row10, C2_row10, C1_row10, C0_row10, nr10]

noncomputable def gr11 (b : ℝ) (c : Fin 24) : ℝ := (if c = 11 then (11 - b * (-2) - b ^ 2 * (-1)) else 0) + (if c = 19 then (2 - b * (-2) - b ^ 2 * (0)) else 0)

noncomputable def gi11 (b : ℝ) (c : Fin 24) : ℝ := (if c = 10 then (-6 * (1 + b * (1))) else 0) + (if c = 20 then (-6 * (-1 + b * (0))) else 0)

theorem gram_row11 (b : ℝ) (c : Fin 24) : ((mode b).conjTranspose * mode b) 11 c = (gr11 b c : ℂ) + (gi11 b c : ℂ) * Complex.I := by
  rw [mode_skew, Matrix.neg_mul]
  simp only [Matrix.neg_apply, Matrix.mul_apply, mode_row11, sum24]
  fin_cases c <;> norm_num [gr11, gi11, mode_row10, mode_row11, mode_row20, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.ext_iff, Complex.mul_re, Complex.mul_im, real_pow_re, real_pow_im] <;> ring

noncomputable def nr11 (h r : ℝ) (c : Fin 24) : ℝ := r ^ 4 * ((if c = 11 then (2 : ℝ) else 0) + (if c = 12 then (-2 : ℝ) else 0) + (if c = 19 then (2 : ℝ) else 0)) + r ^ 2 * h ^ 2 * ((if c = 11 then (8 : ℝ) else 0) + (if c = 12 then (-8 : ℝ) else 0)) + r * h ^ 3 * ((if c = 4 then ((-32 / 3) : ℝ) else 0)) + h ^ 4 * ((if c = 11 then (16 : ℝ) else 0) + (if c = 19 then ((32 / 3) : ℝ) else 0))

theorem numerator_row11 (h r : ℝ) (c : Fin 24) : ZPN209.litN h r 11 c = nr11 h r c := by
  have nw := CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r
  change ZPN209.litN h r = r ^ 4 • C4 + (r ^ 2 * h ^ 2) • C2 + (r * h ^ 3) • C1 + h ^ 4 • C0 at nw
  rw [nw]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, C4_row11, C2_row11, C1_row11, C0_row11, nr11]

end CPhysLow074Mode3Rows10_11Clearing240
