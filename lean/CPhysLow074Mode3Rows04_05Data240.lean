import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows04_05Clearing240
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
theorem normal_form (h r : ℝ) : ZPN209.litN h r =
    r ^ 4 • C4 + (r ^ 2 * h ^ 2) • C2 + (r * h ^ 3) • C1 + h ^ 4 • C0 :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r
theorem sum24 (f : Fin 24 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  simp [Fin.sum_univ_succ]
  ring

theorem X_row_0 (j : Fin 24) : X 0 j = if j = 9 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_1 (j : Fin 24) : X 1 j = if j = 10 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_2 (j : Fin 24) : X 2 j = if j = 11 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_3 (j : Fin 24) : X 3 j = if j = 18 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_4 (j : Fin 24) : X 4 j = if j = 19 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_5 (j : Fin 24) : X 5 j = if j = 20 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_6 (j : Fin 24) : X 6 j = if j = 15 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_7 (j : Fin 24) : X 7 j = if j = 16 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_8 (j : Fin 24) : X 8 j = if j = 17 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_9 (j : Fin 24) : X 9 j = if j = 0 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_10 (j : Fin 24) : X 10 j = if j = 1 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_11 (j : Fin 24) : X 11 j = if j = 2 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_12 (j : Fin 24) : X 12 j = if j = 21 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_13 (j : Fin 24) : X 13 j = if j = 22 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_14 (j : Fin 24) : X 14 j = if j = 23 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_15 (j : Fin 24) : X 15 j = if j = 6 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_16 (j : Fin 24) : X 16 j = if j = 7 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_17 (j : Fin 24) : X 17 j = if j = 8 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_18 (j : Fin 24) : X 18 j = if j = 3 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_19 (j : Fin 24) : X 19 j = if j = 4 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_20 (j : Fin 24) : X 20 j = if j = 5 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_21 (j : Fin 24) : X 21 j = if j = 12 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_22 (j : Fin 24) : X 22 j = if j = 13 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem X_row_23 (j : Fin 24) : X 23 j = if j = 14 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_0 (j : Fin 24) : Y 0 j = if j = 18 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_1 (j : Fin 24) : Y 1 j = if j = 19 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_2 (j : Fin 24) : Y 2 j = if j = 20 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_3 (j : Fin 24) : Y 3 j = if j = 9 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_4 (j : Fin 24) : Y 4 j = if j = 10 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_5 (j : Fin 24) : Y 5 j = if j = 11 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_6 (j : Fin 24) : Y 6 j = if j = 12 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_7 (j : Fin 24) : Y 7 j = if j = 13 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_8 (j : Fin 24) : Y 8 j = if j = 14 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_9 (j : Fin 24) : Y 9 j = if j = 3 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_10 (j : Fin 24) : Y 10 j = if j = 4 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_11 (j : Fin 24) : Y 11 j = if j = 5 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_12 (j : Fin 24) : Y 12 j = if j = 6 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_13 (j : Fin 24) : Y 13 j = if j = 7 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_14 (j : Fin 24) : Y 14 j = if j = 8 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_15 (j : Fin 24) : Y 15 j = if j = 21 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_16 (j : Fin 24) : Y 16 j = if j = 22 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_17 (j : Fin 24) : Y 17 j = if j = 23 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_18 (j : Fin 24) : Y 18 j = if j = 0 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_19 (j : Fin 24) : Y 19 j = if j = 1 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_20 (j : Fin 24) : Y 20 j = if j = 2 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_21 (j : Fin 24) : Y 21 j = if j = 15 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_22 (j : Fin 24) : Y 22 j = if j = 16 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Y_row_23 (j : Fin 24) : Y 23 j = if j = 17 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_0 (j : Fin 24) : L 0 j = 0 := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_1 (j : Fin 24) : L 1 j = if j = 2 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_2 (j : Fin 24) : L 2 j = if j = 1 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_3 (j : Fin 24) : L 3 j = 0 := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_4 (j : Fin 24) : L 4 j = if j = 5 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_5 (j : Fin 24) : L 5 j = if j = 4 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_6 (j : Fin 24) : L 6 j = 0 := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_7 (j : Fin 24) : L 7 j = if j = 8 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_8 (j : Fin 24) : L 8 j = if j = 7 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_9 (j : Fin 24) : L 9 j = 0 := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_10 (j : Fin 24) : L 10 j = if j = 11 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_11 (j : Fin 24) : L 11 j = if j = 10 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_12 (j : Fin 24) : L 12 j = 0 := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_13 (j : Fin 24) : L 13 j = if j = 14 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_14 (j : Fin 24) : L 14 j = if j = 13 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_15 (j : Fin 24) : L 15 j = 0 := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_16 (j : Fin 24) : L 16 j = if j = 17 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_17 (j : Fin 24) : L 17 j = if j = 16 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_18 (j : Fin 24) : L 18 j = 0 := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_19 (j : Fin 24) : L 19 j = if j = 20 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_20 (j : Fin 24) : L 20 j = if j = 19 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_21 (j : Fin 24) : L 21 j = 0 := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_22 (j : Fin 24) : L 22 j = if j = 23 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_23 (j : Fin 24) : L 23 j = if j = 22 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_0 (j : Fin 24) : Tx 0 j = if j = 7 then 1 else (if j = 23 then 1 else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_1 (j : Fin 24) : Tx 1 j = if j = 6 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_2 (j : Fin 24) : Tx 2 j = if j = 21 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_3 (j : Fin 24) : Tx 3 j = if j = 8 then 1 else (if j = 22 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_4 (j : Fin 24) : Tx 4 j = if j = 21 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_5 (j : Fin 24) : Tx 5 j = if j = 6 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_6 (j : Fin 24) : Tx 6 j = if j = 1 then (-1) else (if j = 5 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_7 (j : Fin 24) : Tx 7 j = if j = 0 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_8 (j : Fin 24) : Tx 8 j = if j = 3 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_9 (j : Fin 24) : Tx 9 j = if j = 14 then 1 else (if j = 16 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_10 (j : Fin 24) : Tx 10 j = if j = 15 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_11 (j : Fin 24) : Tx 11 j = if j = 12 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_12 (j : Fin 24) : Tx 12 j = if j = 11 then (-1) else (if j = 19 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_13 (j : Fin 24) : Tx 13 j = if j = 18 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_14 (j : Fin 24) : Tx 14 j = if j = 9 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_15 (j : Fin 24) : Tx 15 j = if j = 10 then 1 else (if j = 20 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_16 (j : Fin 24) : Tx 16 j = if j = 9 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_17 (j : Fin 24) : Tx 17 j = if j = 18 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_18 (j : Fin 24) : Tx 18 j = if j = 13 then 1 else (if j = 17 then 1 else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_19 (j : Fin 24) : Tx 19 j = if j = 12 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_20 (j : Fin 24) : Tx 20 j = if j = 15 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_21 (j : Fin 24) : Tx 21 j = if j = 2 then (-1) else (if j = 4 then 1 else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_22 (j : Fin 24) : Tx 22 j = if j = 3 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tx_row_23 (j : Fin 24) : Tx 23 j = if j = 0 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_0 (j : Fin 24) : Tt 0 j = 0 := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_1 (j : Fin 24) : Tt 1 j = if j = 5 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_2 (j : Fin 24) : Tt 2 j = if j = 4 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_3 (j : Fin 24) : Tt 3 j = 0 := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_4 (j : Fin 24) : Tt 4 j = if j = 2 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_5 (j : Fin 24) : Tt 5 j = if j = 1 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_6 (j : Fin 24) : Tt 6 j = 0 := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_7 (j : Fin 24) : Tt 7 j = if j = 23 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_8 (j : Fin 24) : Tt 8 j = if j = 22 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_9 (j : Fin 24) : Tt 9 j = 0 := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_10 (j : Fin 24) : Tt 10 j = if j = 20 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_11 (j : Fin 24) : Tt 11 j = if j = 19 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_12 (j : Fin 24) : Tt 12 j = 0 := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_13 (j : Fin 24) : Tt 13 j = if j = 17 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_14 (j : Fin 24) : Tt 14 j = if j = 16 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_15 (j : Fin 24) : Tt 15 j = 0 := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_16 (j : Fin 24) : Tt 16 j = if j = 14 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_17 (j : Fin 24) : Tt 17 j = if j = 13 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_18 (j : Fin 24) : Tt 18 j = 0 := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_19 (j : Fin 24) : Tt 19 j = if j = 11 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_20 (j : Fin 24) : Tt 20 j = if j = 10 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_21 (j : Fin 24) : Tt 21 j = 0 := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_22 (j : Fin 24) : Tt 22 j = if j = 8 then 1 else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem Tt_row_23 (j : Fin 24) : Tt 23 j = if j = 7 then (-1) else (0) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_0 (j : Fin 24) : T 0 j = if j = 7 then 1 else (if j = 23 then 1 else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_1 (j : Fin 24) : T 1 j = if j = 5 then (-1) else (if j = 6 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_2 (j : Fin 24) : T 2 j = if j = 4 then 1 else (if j = 21 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_3 (j : Fin 24) : T 3 j = if j = 8 then 1 else (if j = 22 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_4 (j : Fin 24) : T 4 j = if j = 2 then 1 else (if j = 21 then 1 else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_5 (j : Fin 24) : T 5 j = if j = 1 then (-1) else (if j = 6 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_6 (j : Fin 24) : T 6 j = if j = 1 then (-1) else (if j = 5 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_7 (j : Fin 24) : T 7 j = if j = 0 then 1 else (if j = 23 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_8 (j : Fin 24) : T 8 j = if j = 3 then 1 else (if j = 22 then 1 else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_9 (j : Fin 24) : T 9 j = if j = 14 then 1 else (if j = 16 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_10 (j : Fin 24) : T 10 j = if j = 15 then 1 else (if j = 20 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_11 (j : Fin 24) : T 11 j = if j = 12 then (-1) else (if j = 19 then 1 else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_12 (j : Fin 24) : T 12 j = if j = 11 then (-1) else (if j = 19 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_13 (j : Fin 24) : T 13 j = if j = 17 then 1 else (if j = 18 then 1 else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_14 (j : Fin 24) : T 14 j = if j = 9 then 1 else (if j = 16 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_15 (j : Fin 24) : T 15 j = if j = 10 then 1 else (if j = 20 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_16 (j : Fin 24) : T 16 j = if j = 9 then (-1) else (if j = 14 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_17 (j : Fin 24) : T 17 j = if j = 13 then 1 else (if j = 18 then 1 else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_18 (j : Fin 24) : T 18 j = if j = 13 then 1 else (if j = 17 then 1 else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_19 (j : Fin 24) : T 19 j = if j = 11 then 1 else (if j = 12 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_20 (j : Fin 24) : T 20 j = if j = 10 then (-1) else (if j = 15 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_21 (j : Fin 24) : T 21 j = if j = 2 then (-1) else (if j = 4 then 1 else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_22 (j : Fin 24) : T 22 j = if j = 3 then (-1) else (if j = 8 then 1 else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem T_row_23 (j : Fin 24) : T 23 j = if j = 0 then 1 else (if j = 7 then (-1) else (0)) := by
  fin_cases j <;> norm_num [X, Y, L, Tx, Tt, T, kr, slot, fibre, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, adT, adXf, adYf, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row_4 (j : Fin 24) : G 4 j = if j = 5 then (-1) else (0) := by
  fin_cases j <;> simp +decide [G, kr, slot, fibre, L_row_4, Fin.ext_iff, Fin.coe_ofNat_eq_mod, j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7]

theorem G_row_5 (j : Fin 24) : G 5 j = if j = 4 then 1 else (0) := by
  fin_cases j <;> simp +decide [G, kr, slot, fibre, L_row_5, Fin.ext_iff, Fin.coe_ofNat_eq_mod, j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7]

theorem LT_row_0 (j : Fin 24) : (L * Tx) 0 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_0]

theorem LT_row_1 (j : Fin 24) : (L * Tx) 1 j = if j = 21 then 1 else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_1, Tx_row_2]

theorem LT_row_2 (j : Fin 24) : (L * Tx) 2 j = if j = 6 then (-1) else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_2, Tx_row_1]

theorem LT_row_3 (j : Fin 24) : (L * Tx) 3 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_3]

theorem LT_row_4 (j : Fin 24) : (L * Tx) 4 j = if j = 6 then 1 else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_4, Tx_row_5]

theorem LT_row_5 (j : Fin 24) : (L * Tx) 5 j = if j = 21 then 1 else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_5, Tx_row_4]

theorem LT_row_6 (j : Fin 24) : (L * Tx) 6 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_6]

theorem LT_row_7 (j : Fin 24) : (L * Tx) 7 j = if j = 3 then (-1) else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_7, Tx_row_8]

theorem LT_row_8 (j : Fin 24) : (L * Tx) 8 j = if j = 0 then 1 else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_8, Tx_row_7]

theorem LT_row_9 (j : Fin 24) : (L * Tx) 9 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_9]

theorem LT_row_10 (j : Fin 24) : (L * Tx) 10 j = if j = 12 then 1 else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_10, Tx_row_11]

theorem LT_row_11 (j : Fin 24) : (L * Tx) 11 j = if j = 15 then 1 else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_11, Tx_row_10]

theorem LT_row_12 (j : Fin 24) : (L * Tx) 12 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_12]

theorem LT_row_13 (j : Fin 24) : (L * Tx) 13 j = if j = 9 then (-1) else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_13, Tx_row_14]

theorem LT_row_14 (j : Fin 24) : (L * Tx) 14 j = if j = 18 then 1 else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_14, Tx_row_13]

theorem LT_row_15 (j : Fin 24) : (L * Tx) 15 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_15]

theorem LT_row_16 (j : Fin 24) : (L * Tx) 16 j = if j = 18 then (-1) else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_16, Tx_row_17]

theorem LT_row_17 (j : Fin 24) : (L * Tx) 17 j = if j = 9 then (-1) else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_17, Tx_row_16]

theorem LT_row_18 (j : Fin 24) : (L * Tx) 18 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_18]

theorem LT_row_19 (j : Fin 24) : (L * Tx) 19 j = if j = 15 then 1 else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_19, Tx_row_20]

theorem LT_row_20 (j : Fin 24) : (L * Tx) 20 j = if j = 12 then (-1) else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_20, Tx_row_19]

theorem LT_row_21 (j : Fin 24) : (L * Tx) 21 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_21]

theorem LT_row_22 (j : Fin 24) : (L * Tx) 22 j = if j = 0 then (-1) else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_22, Tx_row_23]

theorem LT_row_23 (j : Fin 24) : (L * Tx) 23 j = if j = 3 then (-1) else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, L_row_23, Tx_row_22]

theorem TL_row_0 (j : Fin 24) : (Tx * L) 0 j = if j = 8 then (-1) else (if j = 22 then 1 else (0)) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_0, L_row_7, L_row_23]

theorem TL_row_1 (j : Fin 24) : (Tx * L) 1 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_1, L_row_6]

theorem TL_row_2 (j : Fin 24) : (Tx * L) 2 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_2, L_row_21]

theorem TL_row_3 (j : Fin 24) : (Tx * L) 3 j = if j = 7 then 1 else (if j = 23 then 1 else (0)) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_3, L_row_8, L_row_22]

theorem TL_row_4 (j : Fin 24) : (Tx * L) 4 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_4, L_row_21]

theorem TL_row_5 (j : Fin 24) : (Tx * L) 5 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_5, L_row_6]

theorem TL_row_6 (j : Fin 24) : (Tx * L) 6 j = if j = 2 then 1 else (if j = 4 then (-1) else (0)) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_6, L_row_1, L_row_5]

theorem TL_row_7 (j : Fin 24) : (Tx * L) 7 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_7, L_row_0]

theorem TL_row_8 (j : Fin 24) : (Tx * L) 8 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_8, L_row_3]

theorem TL_row_9 (j : Fin 24) : (Tx * L) 9 j = if j = 13 then 1 else (if j = 17 then 1 else (0)) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_9, L_row_14, L_row_16]

theorem TL_row_10 (j : Fin 24) : (Tx * L) 10 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_10, L_row_15]

theorem TL_row_11 (j : Fin 24) : (Tx * L) 11 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_11, L_row_12]

theorem TL_row_12 (j : Fin 24) : (Tx * L) 12 j = if j = 10 then (-1) else (if j = 20 then 1 else (0)) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_12, L_row_11, L_row_19]

theorem TL_row_13 (j : Fin 24) : (Tx * L) 13 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_13, L_row_18]

theorem TL_row_14 (j : Fin 24) : (Tx * L) 14 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_14, L_row_9]

theorem TL_row_15 (j : Fin 24) : (Tx * L) 15 j = if j = 11 then (-1) else (if j = 19 then (-1) else (0)) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_15, L_row_10, L_row_20]

theorem TL_row_16 (j : Fin 24) : (Tx * L) 16 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_16, L_row_9]

theorem TL_row_17 (j : Fin 24) : (Tx * L) 17 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_17, L_row_18]

theorem TL_row_18 (j : Fin 24) : (Tx * L) 18 j = if j = 14 then (-1) else (if j = 16 then 1 else (0)) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_18, L_row_13, L_row_17]

theorem TL_row_19 (j : Fin 24) : (Tx * L) 19 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_19, L_row_12]

theorem TL_row_20 (j : Fin 24) : (Tx * L) 20 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_20, L_row_15]

theorem TL_row_21 (j : Fin 24) : (Tx * L) 21 j = if j = 1 then (-1) else (if j = 5 then (-1) else (0)) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_21, L_row_2, L_row_4]

theorem TL_row_22 (j : Fin 24) : (Tx * L) 22 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_22, L_row_3]

theorem TL_row_23 (j : Fin 24) : (Tx * L) 23 j = 0 := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tx_row_23, L_row_0]

theorem TT_row_4 (j : Fin 24) : (T * T) 4 j = if j = 2 then (-1) else (if j = 4 then 2 else (if j = 21 then (-1) else (0))) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, T_row_4, T_row_2, T_row_21]

theorem TT_row_5 (j : Fin 24) : (T * T) 5 j = if j = 1 then 1 else (if j = 5 then 2 else (if j = 6 then 1 else (0))) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, T_row_5, T_row_1, T_row_6]

theorem TU_row_4 (j : Fin 24) : (T * Tt) 4 j = if j = 4 then 1 else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, T_row_4, Tt_row_2, Tt_row_21]

theorem TU_row_5 (j : Fin 24) : (T * Tt) 5 j = if j = 5 then 1 else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, T_row_5, Tt_row_1, Tt_row_6]

theorem UT_row_4 (j : Fin 24) : (Tt * T) 4 j = if j = 4 then 1 else (if j = 21 then (-1) else (0)) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tt_row_4, T_row_2]

theorem UT_row_5 (j : Fin 24) : (Tt * T) 5 j = if j = 5 then 1 else (if j = 6 then 1 else (0)) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tt_row_5, T_row_1]

theorem YL_row_4 (j : Fin 24) : (Y * L) 4 j = if j = 11 then 1 else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Y_row_4, L_row_10]

theorem YL_row_5 (j : Fin 24) : (Y * L) 5 j = if j = 10 then (-1) else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Y_row_5, L_row_11]

theorem XT_row_4 (j : Fin 24) : (X * Tx) 4 j = if j = 12 then (-1) else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, X_row_4, Tx_row_19]

theorem XT_row_5 (j : Fin 24) : (X * Tx) 5 j = if j = 15 then (-1) else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, X_row_5, Tx_row_20]

theorem XU_row_4 (j : Fin 24) : (X * Tt) 4 j = if j = 11 then 1 else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, X_row_4, Tt_row_19]

theorem XU_row_5 (j : Fin 24) : (X * Tt) 5 j = if j = 10 then (-1) else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, X_row_5, Tt_row_20]

theorem XY_row_4 (j : Fin 24) : (X * Y) 4 j = if j = 1 then 1 else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, X_row_4, Y_row_19]

theorem XY_row_5 (j : Fin 24) : (X * Y) 5 j = if j = 2 then 1 else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, X_row_5, Y_row_20]

theorem UU_row_4 (j : Fin 24) : (Tt * Tt) 4 j = if j = 4 then 1 else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tt_row_4, Tt_row_2]

theorem UU_row_5 (j : Fin 24) : (Tt * Tt) 5 j = if j = 5 then 1 else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Tt_row_5, Tt_row_1]

theorem YC_row_4 (j : Fin 24) : (Y * (L * Tx - Tx * L)) 4 j = if j = 12 then (-1) else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.sub_apply, Y_row_4, LT_row_10, TL_row_10]

theorem XYL_row_4 (j : Fin 24) : (X * Y * L) 4 j = if j = 2 then (-1) else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, XY_row_4, L_row_1]

theorem C4_row_4 (j : Fin 24) : C4 4 j = if j = 4 then 2 else (0) := by
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, C4, T_row_4, TT_row_4]

theorem C2_row_4 (j : Fin 24) : C2 4 j = if j = 4 then 8 else (0) := by
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, C2, Tx_row_4, TU_row_4, UT_row_4]

theorem C1_row_4 (j : Fin 24) : C1 4 j = if j = 11 then (-32 / 3) else (if j = 12 then (-16 / 3) else (0)) := by
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, C1, YL_row_4, XT_row_4, XU_row_4, YC_row_4]

theorem C0_row_4 (j : Fin 24) : C0 4 j = if j = 2 then (32 / 3) else (if j = 4 then 16 else (0)) := by
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, C0, Tt_row_4, XYL_row_4, UU_row_4]

theorem YC_row_5 (j : Fin 24) : (Y * (L * Tx - Tx * L)) 5 j = if j = 15 then (-1) else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Matrix.sub_apply, Y_row_5, LT_row_11, TL_row_11]

theorem XYL_row_5 (j : Fin 24) : (X * Y * L) 5 j = if j = 1 then 1 else (0) := by
  rw [Matrix.mul_apply, sum24]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, XY_row_5, L_row_2]

theorem C4_row_5 (j : Fin 24) : C4 5 j = if j = 5 then 2 else (0) := by
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, C4, T_row_5, TT_row_5]

theorem C2_row_5 (j : Fin 24) : C2 5 j = if j = 5 then 8 else (0) := by
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, C2, Tx_row_5, TU_row_5, UT_row_5]

theorem C1_row_5 (j : Fin 24) : C1 5 j = if j = 10 then (32 / 3) else (if j = 15 then (-16 / 3) else (0)) := by
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, C1, YL_row_5, XT_row_5, XU_row_5, YC_row_5]

theorem C0_row_5 (j : Fin 24) : C0 5 j = if j = 1 then (-32 / 3) else (if j = 5 then 16 else (0)) := by
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, C0, Tt_row_5, XYL_row_5, UU_row_5]

end CPhysLow074Mode3Rows04_05Clearing240
