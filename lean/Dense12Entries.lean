import Dense12Products
import Dense12Scalars
import Dense12Base
import Dense12Q
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense12
theorem entry_12_2 (z : ℝ) : Q z 12 2 = Pclear z 12 2 := by
  rw [Q_12_2]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_12, rho_IL_12, rho_LL_12, mode_square_12, Lambda_row_12,
    LA_row_12, AL_row_12, AA_row_12]
  simp only [A48_row_2, A48_row_4, A48_row_11, A48_row_12, A48_row_19, A48_row_25, A48_row_29, A48_row_34, A48_row_39, A48_row_44, B48_row_12, Lambda_row_2, Lambda_row_4, Lambda_row_11, Lambda_row_12, Lambda_row_19, Lambda_row_25, Lambda_row_29, Lambda_row_34, Lambda_row_39, Lambda_row_44]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_12_4 (z : ℝ) : Q z 12 4 = Pclear z 12 4 := by
  rw [Q_12_4]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_12, rho_IL_12, rho_LL_12, mode_square_12, Lambda_row_12,
    LA_row_12, AL_row_12, AA_row_12]
  simp only [A48_row_2, A48_row_4, A48_row_11, A48_row_12, A48_row_19, A48_row_25, A48_row_29, A48_row_34, A48_row_39, A48_row_44, B48_row_12, Lambda_row_2, Lambda_row_4, Lambda_row_11, Lambda_row_12, Lambda_row_19, Lambda_row_25, Lambda_row_29, Lambda_row_34, Lambda_row_39, Lambda_row_44]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_12_11 (z : ℝ) : Q z 12 11 = Pclear z 12 11 := by
  rw [Q_12_11]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_12, rho_IL_12, rho_LL_12, mode_square_12, Lambda_row_12,
    LA_row_12, AL_row_12, AA_row_12]
  simp only [A48_row_2, A48_row_4, A48_row_11, A48_row_12, A48_row_19, A48_row_25, A48_row_29, A48_row_34, A48_row_39, A48_row_44, B48_row_12, Lambda_row_2, Lambda_row_4, Lambda_row_11, Lambda_row_12, Lambda_row_19, Lambda_row_25, Lambda_row_29, Lambda_row_34, Lambda_row_39, Lambda_row_44]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_12_12 (z : ℝ) : Q z 12 12 = Pclear z 12 12 := by
  rw [Q_12_12]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_12, rho_IL_12, rho_LL_12, mode_square_12, Lambda_row_12,
    LA_row_12, AL_row_12, AA_row_12]
  simp only [A48_row_2, A48_row_4, A48_row_11, A48_row_12, A48_row_19, A48_row_25, A48_row_29, A48_row_34, A48_row_39, A48_row_44, B48_row_12, Lambda_row_2, Lambda_row_4, Lambda_row_11, Lambda_row_12, Lambda_row_19, Lambda_row_25, Lambda_row_29, Lambda_row_34, Lambda_row_39, Lambda_row_44]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_12_19 (z : ℝ) : Q z 12 19 = Pclear z 12 19 := by
  rw [Q_12_19]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_12, rho_IL_12, rho_LL_12, mode_square_12, Lambda_row_12,
    LA_row_12, AL_row_12, AA_row_12]
  simp only [A48_row_2, A48_row_4, A48_row_11, A48_row_12, A48_row_19, A48_row_25, A48_row_29, A48_row_34, A48_row_39, A48_row_44, B48_row_12, Lambda_row_2, Lambda_row_4, Lambda_row_11, Lambda_row_12, Lambda_row_19, Lambda_row_25, Lambda_row_29, Lambda_row_34, Lambda_row_39, Lambda_row_44]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_12_25 (z : ℝ) : Q z 12 25 = Pclear z 12 25 := by
  rw [Q_12_25]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_12, rho_IL_12, rho_LL_12, mode_square_12, Lambda_row_12,
    LA_row_12, AL_row_12, AA_row_12]
  simp only [A48_row_2, A48_row_4, A48_row_11, A48_row_12, A48_row_19, A48_row_25, A48_row_29, A48_row_34, A48_row_39, A48_row_44, B48_row_12, Lambda_row_2, Lambda_row_4, Lambda_row_11, Lambda_row_12, Lambda_row_19, Lambda_row_25, Lambda_row_29, Lambda_row_34, Lambda_row_39, Lambda_row_44]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_12_29 (z : ℝ) : Q z 12 29 = Pclear z 12 29 := by
  rw [Q_12_29]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_12, rho_IL_12, rho_LL_12, mode_square_12, Lambda_row_12,
    LA_row_12, AL_row_12, AA_row_12]
  simp only [A48_row_2, A48_row_4, A48_row_11, A48_row_12, A48_row_19, A48_row_25, A48_row_29, A48_row_34, A48_row_39, A48_row_44, B48_row_12, Lambda_row_2, Lambda_row_4, Lambda_row_11, Lambda_row_12, Lambda_row_19, Lambda_row_25, Lambda_row_29, Lambda_row_34, Lambda_row_39, Lambda_row_44]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_12_34 (z : ℝ) : Q z 12 34 = Pclear z 12 34 := by
  rw [Q_12_34]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_12, rho_IL_12, rho_LL_12, mode_square_12, Lambda_row_12,
    LA_row_12, AL_row_12, AA_row_12]
  simp only [A48_row_2, A48_row_4, A48_row_11, A48_row_12, A48_row_19, A48_row_25, A48_row_29, A48_row_34, A48_row_39, A48_row_44, B48_row_12, Lambda_row_2, Lambda_row_4, Lambda_row_11, Lambda_row_12, Lambda_row_19, Lambda_row_25, Lambda_row_29, Lambda_row_34, Lambda_row_39, Lambda_row_44]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_12_39 (z : ℝ) : Q z 12 39 = Pclear z 12 39 := by
  rw [Q_12_39]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_12, rho_IL_12, rho_LL_12, mode_square_12, Lambda_row_12,
    LA_row_12, AL_row_12, AA_row_12]
  simp only [A48_row_2, A48_row_4, A48_row_11, A48_row_12, A48_row_19, A48_row_25, A48_row_29, A48_row_34, A48_row_39, A48_row_44, B48_row_12, Lambda_row_2, Lambda_row_4, Lambda_row_11, Lambda_row_12, Lambda_row_19, Lambda_row_25, Lambda_row_29, Lambda_row_34, Lambda_row_39, Lambda_row_44]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_12_44 (z : ℝ) : Q z 12 44 = Pclear z 12 44 := by
  rw [Q_12_44]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_12, rho_IL_12, rho_LL_12, mode_square_12, Lambda_row_12,
    LA_row_12, AL_row_12, AA_row_12]
  simp only [A48_row_2, A48_row_4, A48_row_11, A48_row_12, A48_row_19, A48_row_25, A48_row_29, A48_row_34, A48_row_39, A48_row_44, B48_row_12, Lambda_row_2, Lambda_row_4, Lambda_row_11, Lambda_row_12, Lambda_row_19, Lambda_row_25, Lambda_row_29, Lambda_row_34, Lambda_row_39, Lambda_row_44]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_36_1 (z : ℝ) : Q z 36 1 = Pclear z 36 1 := by
  rw [Q_36_1]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_36, rho_IL_36, rho_LL_36, mode_square_36, Lambda_row_36,
    LA_row_36, AL_row_36, AA_row_36]
  simp only [A48_row_1, A48_row_5, A48_row_10, A48_row_15, A48_row_20, A48_row_26, A48_row_28, A48_row_35, A48_row_36, A48_row_43, B48_row_36, Lambda_row_1, Lambda_row_5, Lambda_row_10, Lambda_row_15, Lambda_row_20, Lambda_row_26, Lambda_row_28, Lambda_row_35, Lambda_row_36, Lambda_row_43]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_36_5 (z : ℝ) : Q z 36 5 = Pclear z 36 5 := by
  rw [Q_36_5]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_36, rho_IL_36, rho_LL_36, mode_square_36, Lambda_row_36,
    LA_row_36, AL_row_36, AA_row_36]
  simp only [A48_row_1, A48_row_5, A48_row_10, A48_row_15, A48_row_20, A48_row_26, A48_row_28, A48_row_35, A48_row_36, A48_row_43, B48_row_36, Lambda_row_1, Lambda_row_5, Lambda_row_10, Lambda_row_15, Lambda_row_20, Lambda_row_26, Lambda_row_28, Lambda_row_35, Lambda_row_36, Lambda_row_43]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_36_10 (z : ℝ) : Q z 36 10 = Pclear z 36 10 := by
  rw [Q_36_10]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_36, rho_IL_36, rho_LL_36, mode_square_36, Lambda_row_36,
    LA_row_36, AL_row_36, AA_row_36]
  simp only [A48_row_1, A48_row_5, A48_row_10, A48_row_15, A48_row_20, A48_row_26, A48_row_28, A48_row_35, A48_row_36, A48_row_43, B48_row_36, Lambda_row_1, Lambda_row_5, Lambda_row_10, Lambda_row_15, Lambda_row_20, Lambda_row_26, Lambda_row_28, Lambda_row_35, Lambda_row_36, Lambda_row_43]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_36_15 (z : ℝ) : Q z 36 15 = Pclear z 36 15 := by
  rw [Q_36_15]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_36, rho_IL_36, rho_LL_36, mode_square_36, Lambda_row_36,
    LA_row_36, AL_row_36, AA_row_36]
  simp only [A48_row_1, A48_row_5, A48_row_10, A48_row_15, A48_row_20, A48_row_26, A48_row_28, A48_row_35, A48_row_36, A48_row_43, B48_row_36, Lambda_row_1, Lambda_row_5, Lambda_row_10, Lambda_row_15, Lambda_row_20, Lambda_row_26, Lambda_row_28, Lambda_row_35, Lambda_row_36, Lambda_row_43]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_36_20 (z : ℝ) : Q z 36 20 = Pclear z 36 20 := by
  rw [Q_36_20]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_36, rho_IL_36, rho_LL_36, mode_square_36, Lambda_row_36,
    LA_row_36, AL_row_36, AA_row_36]
  simp only [A48_row_1, A48_row_5, A48_row_10, A48_row_15, A48_row_20, A48_row_26, A48_row_28, A48_row_35, A48_row_36, A48_row_43, B48_row_36, Lambda_row_1, Lambda_row_5, Lambda_row_10, Lambda_row_15, Lambda_row_20, Lambda_row_26, Lambda_row_28, Lambda_row_35, Lambda_row_36, Lambda_row_43]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_36_26 (z : ℝ) : Q z 36 26 = Pclear z 36 26 := by
  rw [Q_36_26]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_36, rho_IL_36, rho_LL_36, mode_square_36, Lambda_row_36,
    LA_row_36, AL_row_36, AA_row_36]
  simp only [A48_row_1, A48_row_5, A48_row_10, A48_row_15, A48_row_20, A48_row_26, A48_row_28, A48_row_35, A48_row_36, A48_row_43, B48_row_36, Lambda_row_1, Lambda_row_5, Lambda_row_10, Lambda_row_15, Lambda_row_20, Lambda_row_26, Lambda_row_28, Lambda_row_35, Lambda_row_36, Lambda_row_43]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_36_28 (z : ℝ) : Q z 36 28 = Pclear z 36 28 := by
  rw [Q_36_28]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_36, rho_IL_36, rho_LL_36, mode_square_36, Lambda_row_36,
    LA_row_36, AL_row_36, AA_row_36]
  simp only [A48_row_1, A48_row_5, A48_row_10, A48_row_15, A48_row_20, A48_row_26, A48_row_28, A48_row_35, A48_row_36, A48_row_43, B48_row_36, Lambda_row_1, Lambda_row_5, Lambda_row_10, Lambda_row_15, Lambda_row_20, Lambda_row_26, Lambda_row_28, Lambda_row_35, Lambda_row_36, Lambda_row_43]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_36_35 (z : ℝ) : Q z 36 35 = Pclear z 36 35 := by
  rw [Q_36_35]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_36, rho_IL_36, rho_LL_36, mode_square_36, Lambda_row_36,
    LA_row_36, AL_row_36, AA_row_36]
  simp only [A48_row_1, A48_row_5, A48_row_10, A48_row_15, A48_row_20, A48_row_26, A48_row_28, A48_row_35, A48_row_36, A48_row_43, B48_row_36, Lambda_row_1, Lambda_row_5, Lambda_row_10, Lambda_row_15, Lambda_row_20, Lambda_row_26, Lambda_row_28, Lambda_row_35, Lambda_row_36, Lambda_row_43]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_36_36 (z : ℝ) : Q z 36 36 = Pclear z 36 36 := by
  rw [Q_36_36]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_36, rho_IL_36, rho_LL_36, mode_square_36, Lambda_row_36,
    LA_row_36, AL_row_36, AA_row_36]
  simp only [A48_row_1, A48_row_5, A48_row_10, A48_row_15, A48_row_20, A48_row_26, A48_row_28, A48_row_35, A48_row_36, A48_row_43, B48_row_36, Lambda_row_1, Lambda_row_5, Lambda_row_10, Lambda_row_15, Lambda_row_20, Lambda_row_26, Lambda_row_28, Lambda_row_35, Lambda_row_36, Lambda_row_43]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring
theorem entry_36_43 (z : ℝ) : Q z 36 43 = Pclear z 36 43 := by
  rw [Q_36_43]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, rho_N_36, rho_IL_36, rho_LL_36, mode_square_36, Lambda_row_36,
    LA_row_36, AL_row_36, AA_row_36]
  simp only [A48_row_1, A48_row_5, A48_row_10, A48_row_15, A48_row_20, A48_row_26, A48_row_28, A48_row_35, A48_row_36, A48_row_43, B48_row_36, Lambda_row_1, Lambda_row_5, Lambda_row_10, Lambda_row_15, Lambda_row_20, Lambda_row_26, Lambda_row_28, Lambda_row_35, Lambda_row_36, Lambda_row_43]
  norm_num only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false, add_zero, zero_add,
    mul_zero, zero_mul, sub_zero, zero_sub, neg_zero]
  simp only [pA_c0, pA_c1, pA_c2, pA_c3, pA_c4, pA_c5, pB_c0, pB_c1, pB_c2, pB_c3, pB_c4, pB_c5]
  simp only [α, δ, d, b, k, e, B557.pev]
  ring

end Dense12
