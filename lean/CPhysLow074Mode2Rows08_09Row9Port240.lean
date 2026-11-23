import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import Mathlib.Tactic.FinCases
import CPhysLow074Mode2Rows08_09CommonPort240
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators


namespace CPhysLow074Mode2Rows08_09Clearing240
namespace R09


theorem j_row_3 (m : Fin 8) : KWCPhys363.j 3 m = (if m = 6 then (-1 : ℝ) else 0) := by
  rw [j_eq]
  fin_cases m <;> first | rfl | simp [jlit] | norm_num [jlit]

theorem j_row_6 (m : Fin 8) : KWCPhys363.j 6 m = (if m = 3 then (1 : ℝ) else 0) := by
  rw [j_eq]
  fin_cases m <;> first | rfl | simp [jlit] | norm_num [jlit]

theorem base_L_3 (k : Fin 24) : L 3 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_8 (k : Fin 24) : L 8 k = (if k = 7 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_9 (k : Fin 24) : L 9 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_18 (k : Fin 24) : L 18 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_22 (k : Fin 24) : L 22 k = (if k = 23 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_9 (k : Fin 24) : T 9 k = (if k = 14 then (1 : ℝ) else 0) + (if k = 16 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_14 (k : Fin 24) : T 14 k = (if k = 9 then (1 : ℝ) else 0) + (if k = 16 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_16 (k : Fin 24) : T 16 k = (if k = 9 then (-1 : ℝ) else 0) + (if k = 14 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_0 (k : Fin 24) : Tt 0 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_9 (k : Fin 24) : Tt 9 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_14 (k : Fin 24) : Tt 14 k = (if k = 16 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_16 (k : Fin 24) : Tt 16 k = (if k = 14 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_0 (k : Fin 24) : Tx 0 k = (if k = 7 then (1 : ℝ) else 0) + (if k = 23 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_3 (k : Fin 24) : Tx 3 k = (if k = 8 then (1 : ℝ) else 0) + (if k = 22 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_9 (k : Fin 24) : Tx 9 k = (if k = 14 then (1 : ℝ) else 0) + (if k = 16 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_9 (k : Fin 24) : X 9 k = (if k = 0 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_0 (k : Fin 24) : Y 0 k = (if k = 18 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_9 (k : Fin 24) : Y 9 k = (if k = 3 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_G_9 (k : Fin 24) : G 9 k = (if k = 18 then (-1 : ℝ) else 0) := by
  have hj := j_row_3
  simp only [G, kr, Matrix.add_apply]
  rw [show slot (9 : Fin 24) = 3 from rfl, hj]
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_G_18 (k : Fin 24) : G 18 k = (if k = 9 then (1 : ℝ) else 0) := by
  have hj := j_row_6
  simp only [G, kr, Matrix.add_apply]
  rw [show slot (18 : Fin 24) = 6 from rfl, hj]
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem C4_row (k : Fin 24) : C4 9 k =
    (if k = 9 then (2 : ℝ) else 0) + (if k = 14 then (2 : ℝ) else 0) + (if k = 16 then (-2 : ℝ) else 0) := by
  simp [C4, Matrix.mul_apply, base_L_3, base_L_8, base_L_9, base_L_18, base_L_22, base_T_9, base_T_14, base_T_16, base_Tt_0, base_Tt_9, base_Tt_14, base_Tt_16, base_Tx_0, base_Tx_3, base_Tx_9, base_X_9, base_Y_0, base_Y_9,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem C2_row (k : Fin 24) : C2 9 k =
    (if k = 14 then (8 : ℝ) else 0) + (if k = 16 then (-8 : ℝ) else 0) := by
  simp [C2, Matrix.mul_apply, base_L_3, base_L_8, base_L_9, base_L_18, base_L_22, base_T_9, base_T_14, base_T_16, base_Tt_0, base_Tt_9, base_Tt_14, base_Tt_16, base_Tx_0, base_Tx_3, base_Tx_9, base_X_9, base_Y_0, base_Y_9,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem C1_row (k : Fin 24) : C1 9 k =
    0 := by
  simp [C1, Matrix.mul_apply, base_L_3, base_L_8, base_L_9, base_L_18, base_L_22, base_T_9, base_T_14, base_T_16, base_Tt_0, base_Tt_9, base_Tt_14, base_Tt_16, base_Tx_0, base_Tx_3, base_Tx_9, base_X_9, base_Y_0, base_Y_9,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem C0_row (k : Fin 24) : C0 9 k =
    0 := by
  simp [C0, Matrix.mul_apply, base_L_3, base_L_8, base_L_9, base_L_18, base_L_22, base_T_9, base_T_14, base_T_16, base_Tt_0, base_Tt_9, base_Tt_14, base_Tt_16, base_Tx_0, base_Tx_3, base_Tx_9, base_X_9, base_Y_0, base_Y_9,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem GG_row (k : Fin 24) : (G * G) 9 k =
    (if k = 9 then (-1 : ℝ) else 0) := by
  simp [Matrix.mul_apply, base_G_9, base_G_18, base_L_3, base_L_8, base_L_9, base_L_18, base_L_22,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem GL_row (k : Fin 24) : (G * L) 9 k =
    0 := by
  simp [Matrix.mul_apply, base_G_9, base_G_18, base_L_3, base_L_8, base_L_9, base_L_18, base_L_22,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem LL_row (k : Fin 24) : (L * L) 9 k =
    0 := by
  simp [Matrix.mul_apply, base_G_9, base_G_18, base_L_3, base_L_8, base_L_9, base_L_18, base_L_22,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem qg9_0 : B557.pget B074.Q_n2g0 1 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg9_1 : B557.pget B074.Q_n2g0 1 1 = [81, 0, 1068, 0, 6436, 0, 1236, 0, -17642, 0, 1236, 0, 6436, 0, 1068, 0, 81] := by
  decide +kernel

theorem qg9_2 : B557.pget B074.Q_n2g0 1 2 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by
  decide +kernel

theorem qg9_3 : B557.pget B074.Q_n2g0 1 3 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by
  decide +kernel

theorem qg9_4 : B557.pget B074.Q_n2g0 1 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg9_5 : B557.pget B074.Q_n2g0 1 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg9_6 : B557.pget B074.Q_n2g0 1 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg9_7 : B557.pget B074.Q_n2g0 1 7 = [0, 0, -864, 0, -4032, 0, -672, 0, 11136, 0, -672, 0, -4032, 0, -864, 0, 0] := by
  decide +kernel

theorem qg33_0 : B557.pget B074.Q_n2g3 5 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg33_1 : B557.pget B074.Q_n2g3 5 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg33_2 : B557.pget B074.Q_n2g3 5 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg33_3 : B557.pget B074.Q_n2g3 5 3 = [0, 0, 864, 0, 4032, 0, 672, 0, -11136, 0, 672, 0, 4032, 0, 864, 0, 0] := by
  decide +kernel

theorem qg33_4 : B557.pget B074.Q_n2g3 5 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg33_5 : B557.pget B074.Q_n2g3 5 5 = [81, 0, 1068, 0, 6436, 0, 1236, 0, -17642, 0, 1236, 0, 6436, 0, 1068, 0, 81] := by
  decide +kernel

theorem qg33_6 : B557.pget B074.Q_n2g3 5 6 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by
  decide +kernel

theorem qg33_7 : B557.pget B074.Q_n2g3 5 7 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by
  decide +kernel

theorem qLL_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 0 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 1 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 2 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 3 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 4 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 5 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 6 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 7 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 8 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 9 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 10 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 11 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 12 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 13 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 14 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 15 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 16 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 17 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 18 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 19 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 20 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 21 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 22 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLL_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 23 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.castAdd 24 k) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 k := by
  fin_cases k
  · exact qLL_0 z hz0 hz1
  · exact qLL_1 z hz0 hz1
  · exact qLL_2 z hz0 hz1
  · exact qLL_3 z hz0 hz1
  · exact qLL_4 z hz0 hz1
  · exact qLL_5 z hz0 hz1
  · exact qLL_6 z hz0 hz1
  · exact qLL_7 z hz0 hz1
  · exact qLL_8 z hz0 hz1
  · exact qLL_9 z hz0 hz1
  · exact qLL_10 z hz0 hz1
  · exact qLL_11 z hz0 hz1
  · exact qLL_12 z hz0 hz1
  · exact qLL_13 z hz0 hz1
  · exact qLL_14 z hz0 hz1
  · exact qLL_15 z hz0 hz1
  · exact qLL_16 z hz0 hz1
  · exact qLL_17 z hz0 hz1
  · exact qLL_18 z hz0 hz1
  · exact qLL_19 z hz0 hz1
  · exact qLL_20 z hz0 hz1
  · exact qLL_21 z hz0 hz1
  · exact qLL_22 z hz0 hz1
  · exact qLL_23 z hz0 hz1

theorem qLR_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 0) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 1) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 2) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 3) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 4) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 5) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 6) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 7) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 8) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 9) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 10) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 11) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 12) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 13) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 14) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 15) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 16) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 17) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 18) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 19) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 20) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 21) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 22) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem qLR_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 23) := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg9_0, qg9_1, qg9_2, qg9_3, qg9_4, qg9_5, qg9_6, qg9_7] <;> ring

theorem quad_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 (9 : Fin 24)) (Fin.natAdd 24 k) = -(mult z * iraw (2 * z / (1 + z ^ 2)) 9 k) := by
  fin_cases k
  · exact qLR_0 z hz0 hz1
  · exact qLR_1 z hz0 hz1
  · exact qLR_2 z hz0 hz1
  · exact qLR_3 z hz0 hz1
  · exact qLR_4 z hz0 hz1
  · exact qLR_5 z hz0 hz1
  · exact qLR_6 z hz0 hz1
  · exact qLR_7 z hz0 hz1
  · exact qLR_8 z hz0 hz1
  · exact qLR_9 z hz0 hz1
  · exact qLR_10 z hz0 hz1
  · exact qLR_11 z hz0 hz1
  · exact qLR_12 z hz0 hz1
  · exact qLR_13 z hz0 hz1
  · exact qLR_14 z hz0 hz1
  · exact qLR_15 z hz0 hz1
  · exact qLR_16 z hz0 hz1
  · exact qLR_17 z hz0 hz1
  · exact qLR_18 z hz0 hz1
  · exact qLR_19 z hz0 hz1
  · exact qLR_20 z hz0 hz1
  · exact qLR_21 z hz0 hz1
  · exact qLR_22 z hz0 hz1
  · exact qLR_23 z hz0 hz1

theorem qRL_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (0 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 0 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (1 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 1 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (2 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 2 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (3 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 3 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (4 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 4 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 5 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (6 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 6 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (7 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 7 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (8 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 8 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (9 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 9 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (10 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 10 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (11 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 11 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (12 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 12 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (13 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 13 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (14 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 14 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 15 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (16 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 16 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (17 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 17 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (18 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 18 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (19 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 19 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 20 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (21 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 21 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (22 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 22 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRL_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 (23 : Fin 24)) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 23 := by
  rw [clear_iraw z hz0 hz1]
  simp only [clearedIm, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem quad_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.castAdd 24 k) = mult z * iraw (2 * z / (1 + z ^ 2)) 9 k := by
  fin_cases k
  · exact qRL_0 z hz0 hz1
  · exact qRL_1 z hz0 hz1
  · exact qRL_2 z hz0 hz1
  · exact qRL_3 z hz0 hz1
  · exact qRL_4 z hz0 hz1
  · exact qRL_5 z hz0 hz1
  · exact qRL_6 z hz0 hz1
  · exact qRL_7 z hz0 hz1
  · exact qRL_8 z hz0 hz1
  · exact qRL_9 z hz0 hz1
  · exact qRL_10 z hz0 hz1
  · exact qRL_11 z hz0 hz1
  · exact qRL_12 z hz0 hz1
  · exact qRL_13 z hz0 hz1
  · exact qRL_14 z hz0 hz1
  · exact qRL_15 z hz0 hz1
  · exact qRL_16 z hz0 hz1
  · exact qRL_17 z hz0 hz1
  · exact qRL_18 z hz0 hz1
  · exact qRL_19 z hz0 hz1
  · exact qRL_20 z hz0 hz1
  · exact qRL_21 z hz0 hz1
  · exact qRL_22 z hz0 hz1
  · exact qRL_23 z hz0 hz1

theorem qRR_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (0 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 0 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (1 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 1 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 2 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (3 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 3 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 4 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (5 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 5 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (6 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 6 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (7 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 7 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (8 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 8 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (9 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 9 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (10 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 10 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 11 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 12 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (13 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 13 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (14 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 14 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (15 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 15 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (16 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 16 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (17 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 17 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (18 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 18 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 19 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (20 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 20 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (21 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 21 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (22 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 22 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem qRR_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 (23 : Fin 24)) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 23 := by
  rw [clear_rraw z hz0 hz1]
  simp only [clearedRe, C4_row, C2_row, C1_row, C0_row, GG_row, GL_row, LL_row, base_G_9, base_L_9, Matrix.one_apply]
  simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg33_0, qg33_1, qg33_2, qg33_3, qg33_4, qg33_5, qg33_6, qg33_7] <;> ring

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 (9 : Fin 24)) (Fin.natAdd 24 k) = mult z * rraw (2 * z / (1 + z ^ 2)) 9 k := by
  fin_cases k
  · exact qRR_0 z hz0 hz1
  · exact qRR_1 z hz0 hz1
  · exact qRR_2 z hz0 hz1
  · exact qRR_3 z hz0 hz1
  · exact qRR_4 z hz0 hz1
  · exact qRR_5 z hz0 hz1
  · exact qRR_6 z hz0 hz1
  · exact qRR_7 z hz0 hz1
  · exact qRR_8 z hz0 hz1
  · exact qRR_9 z hz0 hz1
  · exact qRR_10 z hz0 hz1
  · exact qRR_11 z hz0 hz1
  · exact qRR_12 z hz0 hz1
  · exact qRR_13 z hz0 hz1
  · exact qRR_14 z hz0 hz1
  · exact qRR_15 z hz0 hz1
  · exact qRR_16 z hz0 hz1
  · exact qRR_17 z hz0 hz1
  · exact qRR_18 z hz0 hz1
  · exact qRR_19 z hz0 hz1
  · exact qRR_20 z hz0 hz1
  · exact qRR_21 z hz0 hz1
  · exact qRR_22 z hz0 hz1
  · exact qRR_23 z hz0 hz1

theorem assembled (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 9 ∨ i.val = 33) :
    qmat z i j = mult z * realify (ephysical (2 * z / (1 + z ^ 2))) i j := by
  rcases hi with hi | hi
  · obtain rfl : i = Fin.castAdd 24 (9 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [realify_LL]; exact quad_LL z hz0 hz1 k
    | right k => rw [realify_LR, mul_neg]; exact quad_LR z hz0 hz1 k
  · obtain rfl : i = Fin.natAdd 24 (9 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [realify_RL]; exact quad_RL z hz0 hz1 k
    | right k => rw [realify_RR]; exact quad_RR z hz0 hz1 k

end R09
end CPhysLow074Mode2Rows08_09Clearing240
