import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows00_01Row00Port240
noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT
noncomputable def T : Mat24 := Tx + Tt
noncomputable def C4 : Mat24 := T + T * T
noncomputable def C2 : Mat24 := (4 : ℝ) • Tx + (4 : ℝ) • (T * Tt + Tt * T)
noncomputable def C1 : Mat24 := (-(16 / 3 : ℝ)) • (Y * L) +
  (8 / 3 : ℝ) • (X * Tx) - (16 / 3 : ℝ) • (X * Tt) +
  (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))
noncomputable def C0 : Mat24 := (16 / 3 : ℝ) • Tt -
  (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)

theorem X_r0 (j : Fin 24) : X 0 j = (if j = 9 then -1 else 0) := by
  fin_cases j <;> norm_num [X, Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_r0 (j : Fin 24) : Y 0 j = (if j = 18 then -1 else 0) := by
  fin_cases j <;> norm_num [Y, Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_r9 (j : Fin 24) : Y 9 j = (if j = 3 then 1 else 0) := by
  fin_cases j <;> norm_num [Y, Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_r0 (j : Fin 24) : L 0 j = 0 := by
  fin_cases j <;> norm_num [L, Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_r3 (j : Fin 24) : L 3 j = 0 := by
  fin_cases j <;> norm_num [L, Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_r18 (j : Fin 24) : L 18 j = 0 := by
  fin_cases j <;> norm_num [L, Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_r13 (j : Fin 24) : L 13 j = (if j = 14 then -1 else 0) := by
  fin_cases j <;> norm_num [L, Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_r17 (j : Fin 24) : L 17 j = (if j = 16 then 1 else 0) := by
  fin_cases j <;> norm_num [L, Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_r0 (j : Fin 24) : Tx 0 j = (if j = 7 then 1 else 0) + (if j = 23 then 1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_r7 (j : Fin 24) : Tx 7 j = (if j = 0 then 1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_r23 (j : Fin 24) : Tx 23 j = (if j = 0 then 1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_r9 (j : Fin 24) : Tx 9 j = (if j = 14 then 1 else 0) + (if j = 16 then -1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_r18 (j : Fin 24) : Tx 18 j = (if j = 13 then 1 else 0) + (if j = 17 then 1 else 0) := by
  fin_cases j <;> norm_num [Tx, Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_r0 (j : Fin 24) : Tt 0 j = 0 := by
  fin_cases j <;> norm_num [Tt, Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_r7 (j : Fin 24) : Tt 7 j = (if j = 23 then -1 else 0) := by
  fin_cases j <;> norm_num [Tt, Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_r23 (j : Fin 24) : Tt 23 j = (if j = 7 then -1 else 0) := by
  fin_cases j <;> norm_num [Tt, Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_r9 (j : Fin 24) : Tt 9 j = 0 := by
  fin_cases j <;> norm_num [Tt, Tx, Tt, X, Y, L, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem j_r0 (k : Fin 8) : j 0 k = 0 := by
  fin_cases k
  · exact j_entry0_0
  · exact j_entry0_1
  · exact j_entry0_2
  · exact j_entry0_3
  · exact j_entry0_4
  · exact j_entry0_5
  · exact j_entry0_6
  · exact j_entry0_7

theorem G_r0 (k : Fin 24) : G 0 k = 0 := by
  change j 0 (slot k) * _ + L 0 k = 0
  rw [j_r0, L_r0]
  ring

theorem T_r0 (j : Fin 24) : T 0 j = (if j = 7 then 1 else 0) + (if j = 23 then 1 else 0) := by
  simp only [T, Matrix.add_apply, Tx_r0, Tt_r0]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_r7 (j : Fin 24) : T 7 j = (if j = 0 then 1 else 0) + (if j = 23 then -1 else 0) := by
  simp only [T, Matrix.add_apply, Tx_r7, Tt_r7]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_r23 (j : Fin 24) : T 23 j = (if j = 0 then 1 else 0) + (if j = 7 then -1 else 0) := by
  simp only [T, Matrix.add_apply, Tx_r23, Tt_r23]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem YL9_r9 (j : Fin 24) : (Y * L) 9 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [Y_r9, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, L_r3]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem LTx18_r18 (j : Fin 24) : (L * Tx) 18 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [L_r18, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TxL18_r18 (j : Fin 24) : (Tx * L) 18 j = (if j = 14 then -1 else 0) + (if j = 16 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [Tx_r18, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, L_r13, L_r17]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TT_r0 (j : Fin 24) : (T * T) 0 j = (if j = 0 then 2 else 0) + (if j = 7 then -1 else 0) + (if j = 23 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [T_r0, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, T_r7, T_r23]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TTt_r0 (j : Fin 24) : (T * Tt) 0 j = (if j = 7 then -1 else 0) + (if j = 23 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [T_r0, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Tt_r7, Tt_r23]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TtT_r0 (j : Fin 24) : (Tt * T) 0 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [Tt_r0, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem YL_r0 (j : Fin 24) : (Y * L) 0 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [Y_r0, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, L_r18]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XTx_r0 (j : Fin 24) : (X * Tx) 0 j = (if j = 14 then -1 else 0) + (if j = 16 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [X_r0, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Tx_r9]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XTt_r0 (j : Fin 24) : (X * Tt) 0 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [X_r0, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Tt_r9]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem XYL_r0 (j : Fin 24) : (X * (Y * L)) 0 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [X_r0, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, YL9_r9]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem TtTt_r0 (j : Fin 24) : (Tt * Tt) 0 j = 0 := by
  rw [Matrix.mul_apply]
  simp only [Tt_r0, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Ycomm_r0 (j : Fin 24) : (Y * (L * Tx - Tx * L)) 0 j = (if j = 14 then -1 else 0) + (if j = 16 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [Y_r0, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, Matrix.sub_apply, LTx18_r18, TxL18_r18]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C4_r0 (j : Fin 24) : C4 0 j = (if j = 0 then 2 else 0) := by
  simp only [C4, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, T_r0, Tx_r0, Tt_r0, TT_r0, TTt_r0, TtT_r0, YL_r0, XTx_r0, XTt_r0, XYL_r0, TtTt_r0, Ycomm_r0]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C2_r0 (j : Fin 24) : C2 0 j = 0 := by
  simp only [C2, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, T_r0, Tx_r0, Tt_r0, TT_r0, TTt_r0, TtT_r0, YL_r0, XTx_r0, XTt_r0, XYL_r0, TtTt_r0, Ycomm_r0]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C1_r0 (j : Fin 24) : C1 0 j = (if j = 14 then (-16 / 3 : ℝ) else 0) + (if j = 16 then (16 / 3 : ℝ) else 0) := by
  simp only [C1, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, T_r0, Tx_r0, Tt_r0, TT_r0, TTt_r0, TtT_r0, YL_r0, XTx_r0, XTt_r0, XYL_r0, TtTt_r0, Ycomm_r0]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C0_r0 (j : Fin 24) : C0 0 j = 0 := by
  simp only [C0, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, T_r0, Tx_r0, Tt_r0, TT_r0, TTt_r0, TtT_r0, YL_r0, XTx_r0, XTt_r0, XYL_r0, TtTt_r0, Ycomm_r0]
  all_goals fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

end CPhysLow074Mode2Rows00_01Row00Port240
