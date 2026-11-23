import CPhysData
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysMeridianPotentialLowerBound161
open KWCPhys363
noncomputable def txTable : Mat24 := fun i j =>
  match i.val, j.val with
  | 0, 7 => 1
  | 0, 23 => 1
  | 1, 6 => -1
  | 2, 21 => -1
  | 3, 8 => 1
  | 3, 22 => -1
  | 4, 21 => 1
  | 5, 6 => -1
  | 6, 1 => -1
  | 6, 5 => -1
  | 7, 0 => 1
  | 8, 3 => 1
  | 9, 14 => 1
  | 9, 16 => -1
  | 10, 15 => 1
  | 11, 12 => -1
  | 12, 11 => -1
  | 12, 19 => -1
  | 13, 18 => 1
  | 14, 9 => 1
  | 15, 10 => 1
  | 15, 20 => -1
  | 16, 9 => -1
  | 17, 18 => 1
  | 18, 13 => 1
  | 18, 17 => 1
  | 19, 12 => -1
  | 20, 15 => -1
  | 21, 2 => -1
  | 21, 4 => 1
  | 22, 3 => -1
  | 23, 0 => 1
  | _, _ => 0

noncomputable def ttTable : Mat24 := fun i j =>
  match i.val, j.val with
  | 1, 5 => -1
  | 2, 4 => 1
  | 4, 2 => 1
  | 5, 1 => -1
  | 7, 23 => -1
  | 8, 22 => 1
  | 10, 20 => -1
  | 11, 19 => 1
  | 13, 17 => 1
  | 14, 16 => -1
  | 16, 14 => -1
  | 17, 13 => 1
  | 19, 11 => 1
  | 20, 10 => -1
  | 22, 8 => 1
  | 23, 7 => -1
  | _, _ => 0

noncomputable def xTable : Mat24 := fun i j =>
  match i.val, j.val with
  | 0, 9 => -1
  | 1, 10 => -1
  | 2, 11 => -1
  | 3, 18 => 1
  | 4, 19 => 1
  | 5, 20 => 1
  | 6, 15 => -1
  | 7, 16 => -1
  | 8, 17 => -1
  | 9, 0 => 1
  | 10, 1 => 1
  | 11, 2 => 1
  | 12, 21 => -1
  | 13, 22 => -1
  | 14, 23 => -1
  | 15, 6 => 1
  | 16, 7 => 1
  | 17, 8 => 1
  | 18, 3 => -1
  | 19, 4 => -1
  | 20, 5 => -1
  | 21, 12 => 1
  | 22, 13 => 1
  | 23, 14 => 1
  | _, _ => 0

noncomputable def yTable : Mat24 := fun i j =>
  match i.val, j.val with
  | 0, 18 => -1
  | 1, 19 => -1
  | 2, 20 => -1
  | 3, 9 => -1
  | 4, 10 => -1
  | 5, 11 => -1
  | 6, 12 => 1
  | 7, 13 => 1
  | 8, 14 => 1
  | 9, 3 => 1
  | 10, 4 => 1
  | 11, 5 => 1
  | 12, 6 => -1
  | 13, 7 => -1
  | 14, 8 => -1
  | 15, 21 => -1
  | 16, 22 => -1
  | 17, 23 => -1
  | 18, 0 => 1
  | 19, 1 => 1
  | 20, 2 => 1
  | 21, 15 => 1
  | 22, 16 => 1
  | 23, 17 => 1
  | _, _ => 0

noncomputable def lTable : Mat24 := fun i j =>
  match i.val, j.val with
  | 1, 2 => -1
  | 2, 1 => 1
  | 4, 5 => -1
  | 5, 4 => 1
  | 7, 8 => -1
  | 8, 7 => 1
  | 10, 11 => -1
  | 11, 10 => 1
  | 13, 14 => -1
  | 14, 13 => 1
  | 16, 17 => -1
  | 17, 16 => 1
  | 19, 20 => -1
  | 20, 19 => 1
  | 22, 23 => -1
  | 23, 22 => 1
  | _, _ => 0

noncomputable def P0 : Mat24 := fun i j =>
  match i.val, j.val with
  | 1, 1 => 16
  | 1, 5 => (-32 / 3 : ℝ)
  | 2, 2 => 16
  | 2, 4 => (32 / 3 : ℝ)
  | 4, 2 => (32 / 3 : ℝ)
  | 4, 4 => 16
  | 5, 1 => (-32 / 3 : ℝ)
  | 5, 5 => 16
  | 7, 7 => 16
  | 8, 8 => 16
  | 10, 10 => 16
  | 10, 20 => (-32 / 3 : ℝ)
  | 11, 11 => 16
  | 11, 19 => (32 / 3 : ℝ)
  | 13, 13 => 16
  | 14, 14 => 16
  | 16, 16 => 16
  | 17, 17 => 16
  | 19, 11 => (32 / 3 : ℝ)
  | 19, 19 => 16
  | 20, 10 => (-32 / 3 : ℝ)
  | 20, 20 => 16
  | 22, 22 => 16
  | 23, 23 => 16
  | _, _ => 0

noncomputable def P1 : Mat24 := fun i j =>
  match i.val, j.val with
  | 0, 14 => (-16 / 3 : ℝ)
  | 0, 16 => (16 / 3 : ℝ)
  | 1, 15 => (-16 / 3 : ℝ)
  | 1, 20 => (-32 / 3 : ℝ)
  | 2, 12 => (16 / 3 : ℝ)
  | 2, 19 => (32 / 3 : ℝ)
  | 3, 13 => (16 / 3 : ℝ)
  | 3, 17 => (16 / 3 : ℝ)
  | 4, 11 => (-32 / 3 : ℝ)
  | 4, 12 => (-16 / 3 : ℝ)
  | 5, 10 => (32 / 3 : ℝ)
  | 5, 15 => (-16 / 3 : ℝ)
  | 10, 5 => (32 / 3 : ℝ)
  | 11, 4 => (-32 / 3 : ℝ)
  | 12, 2 => (16 / 3 : ℝ)
  | 12, 4 => (-16 / 3 : ℝ)
  | 13, 3 => (16 / 3 : ℝ)
  | 14, 0 => (-16 / 3 : ℝ)
  | 15, 1 => (-16 / 3 : ℝ)
  | 15, 5 => (-16 / 3 : ℝ)
  | 16, 0 => (16 / 3 : ℝ)
  | 17, 3 => (16 / 3 : ℝ)
  | 19, 2 => (32 / 3 : ℝ)
  | 20, 1 => (-32 / 3 : ℝ)
  | _, _ => 0

noncomputable def P2 : Mat24 := fun i j =>
  match i.val, j.val with
  | 1, 1 => 8
  | 2, 2 => 8
  | 4, 4 => 8
  | 5, 5 => 8
  | 7, 7 => 8
  | 8, 8 => 8
  | 9, 14 => 8
  | 9, 16 => -8
  | 10, 10 => 8
  | 10, 15 => 8
  | 11, 11 => 8
  | 11, 12 => -8
  | 12, 11 => -8
  | 12, 19 => -8
  | 13, 13 => 8
  | 13, 18 => 8
  | 14, 9 => 8
  | 14, 14 => 8
  | 15, 10 => 8
  | 15, 20 => -8
  | 16, 9 => -8
  | 16, 16 => 8
  | 17, 17 => 8
  | 17, 18 => 8
  | 18, 13 => 8
  | 18, 17 => 8
  | 19, 12 => -8
  | 19, 19 => 8
  | 20, 15 => -8
  | 20, 20 => 8
  | 22, 22 => 8
  | 23, 23 => 8
  | _, _ => 0

noncomputable def P4 : Mat24 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 2
  | 1, 1 => 2
  | 2, 2 => 2
  | 3, 3 => 2
  | 4, 4 => 2
  | 5, 5 => 2
  | 6, 6 => 2
  | 7, 7 => 2
  | 8, 8 => 2
  | 9, 9 => 2
  | 9, 14 => 2
  | 9, 16 => -2
  | 10, 10 => 2
  | 10, 15 => 2
  | 10, 20 => -2
  | 11, 11 => 2
  | 11, 12 => -2
  | 11, 19 => 2
  | 12, 11 => -2
  | 12, 12 => 2
  | 12, 19 => -2
  | 13, 13 => 2
  | 13, 17 => 2
  | 13, 18 => 2
  | 14, 9 => 2
  | 14, 14 => 2
  | 14, 16 => -2
  | 15, 10 => 2
  | 15, 15 => 2
  | 15, 20 => -2
  | 16, 9 => -2
  | 16, 14 => -2
  | 16, 16 => 2
  | 17, 13 => 2
  | 17, 17 => 2
  | 17, 18 => 2
  | 18, 13 => 2
  | 18, 17 => 2
  | 18, 18 => 2
  | 19, 11 => 2
  | 19, 12 => -2
  | 19, 19 => 2
  | 20, 10 => -2
  | 20, 15 => -2
  | 20, 20 => 2
  | 21, 21 => 2
  | 22, 22 => 2
  | 23, 23 => 2
  | _, _ => 0

theorem txTable_row_0 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 0 j = txTable 0 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_1 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 1 j = txTable 1 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_2 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 2 j = txTable 2 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_3 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 3 j = txTable 3 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_4 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 4 j = txTable 4 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_5 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 5 j = txTable 5 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_6 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 6 j = txTable 6 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_7 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 7 j = txTable 7 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_8 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 8 j = txTable 8 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_9 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 9 j = txTable 9 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_10 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 10 j = txTable 10 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_11 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 11 j = txTable 11 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_12 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 12 j = txTable 12 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_13 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 13 j = txTable 13 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_14 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 14 j = txTable 14 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_15 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 15 j = txTable 15 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_16 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 16 j = txTable 16 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_17 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 17 j = txTable 17 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_18 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 18 j = txTable 18 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_19 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 19 j = txTable 19 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_20 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 20 j = txTable 20 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_21 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 21 j = txTable 21 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_22 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 22 j = txTable 22 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_row_23 (j : Fin 24) : (kr Kmat0 adXf + kr Kmat1 adYf) 23 j = txTable 23 j := by
  fin_cases j <;> norm_num [txTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem txTable_literal : kr Kmat0 adXf + kr Kmat1 adYf = txTable := by
  ext i j
  fin_cases i
  · exact txTable_row_0 j
  · exact txTable_row_1 j
  · exact txTable_row_2 j
  · exact txTable_row_3 j
  · exact txTable_row_4 j
  · exact txTable_row_5 j
  · exact txTable_row_6 j
  · exact txTable_row_7 j
  · exact txTable_row_8 j
  · exact txTable_row_9 j
  · exact txTable_row_10 j
  · exact txTable_row_11 j
  · exact txTable_row_12 j
  · exact txTable_row_13 j
  · exact txTable_row_14 j
  · exact txTable_row_15 j
  · exact txTable_row_16 j
  · exact txTable_row_17 j
  · exact txTable_row_18 j
  · exact txTable_row_19 j
  · exact txTable_row_20 j
  · exact txTable_row_21 j
  · exact txTable_row_22 j
  · exact txTable_row_23 j

theorem ttTable_row_0 (j : Fin 24) : (kr Kmat2 adT) 0 j = ttTable 0 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_1 (j : Fin 24) : (kr Kmat2 adT) 1 j = ttTable 1 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_2 (j : Fin 24) : (kr Kmat2 adT) 2 j = ttTable 2 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_3 (j : Fin 24) : (kr Kmat2 adT) 3 j = ttTable 3 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_4 (j : Fin 24) : (kr Kmat2 adT) 4 j = ttTable 4 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_5 (j : Fin 24) : (kr Kmat2 adT) 5 j = ttTable 5 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_6 (j : Fin 24) : (kr Kmat2 adT) 6 j = ttTable 6 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_7 (j : Fin 24) : (kr Kmat2 adT) 7 j = ttTable 7 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_8 (j : Fin 24) : (kr Kmat2 adT) 8 j = ttTable 8 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_9 (j : Fin 24) : (kr Kmat2 adT) 9 j = ttTable 9 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_10 (j : Fin 24) : (kr Kmat2 adT) 10 j = ttTable 10 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_11 (j : Fin 24) : (kr Kmat2 adT) 11 j = ttTable 11 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_12 (j : Fin 24) : (kr Kmat2 adT) 12 j = ttTable 12 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_13 (j : Fin 24) : (kr Kmat2 adT) 13 j = ttTable 13 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_14 (j : Fin 24) : (kr Kmat2 adT) 14 j = ttTable 14 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_15 (j : Fin 24) : (kr Kmat2 adT) 15 j = ttTable 15 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_16 (j : Fin 24) : (kr Kmat2 adT) 16 j = ttTable 16 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_17 (j : Fin 24) : (kr Kmat2 adT) 17 j = ttTable 17 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_18 (j : Fin 24) : (kr Kmat2 adT) 18 j = ttTable 18 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_19 (j : Fin 24) : (kr Kmat2 adT) 19 j = ttTable 19 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_20 (j : Fin 24) : (kr Kmat2 adT) 20 j = ttTable 20 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_21 (j : Fin 24) : (kr Kmat2 adT) 21 j = ttTable 21 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_22 (j : Fin 24) : (kr Kmat2 adT) 22 j = ttTable 22 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_row_23 (j : Fin 24) : (kr Kmat2 adT) 23 j = ttTable 23 j := by
  fin_cases j <;> norm_num [ttTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem ttTable_literal : kr Kmat2 adT = ttTable := by
  ext i j
  fin_cases i
  · exact ttTable_row_0 j
  · exact ttTable_row_1 j
  · exact ttTable_row_2 j
  · exact ttTable_row_3 j
  · exact ttTable_row_4 j
  · exact ttTable_row_5 j
  · exact ttTable_row_6 j
  · exact ttTable_row_7 j
  · exact ttTable_row_8 j
  · exact ttTable_row_9 j
  · exact ttTable_row_10 j
  · exact ttTable_row_11 j
  · exact ttTable_row_12 j
  · exact ttTable_row_13 j
  · exact ttTable_row_14 j
  · exact ttTable_row_15 j
  · exact ttTable_row_16 j
  · exact ttTable_row_17 j
  · exact ttTable_row_18 j
  · exact ttTable_row_19 j
  · exact ttTable_row_20 j
  · exact ttTable_row_21 j
  · exact ttTable_row_22 j
  · exact ttTable_row_23 j

theorem xTable_row_0 (j : Fin 24) : (X) 0 j = xTable 0 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_1 (j : Fin 24) : (X) 1 j = xTable 1 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_2 (j : Fin 24) : (X) 2 j = xTable 2 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_3 (j : Fin 24) : (X) 3 j = xTable 3 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_4 (j : Fin 24) : (X) 4 j = xTable 4 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_5 (j : Fin 24) : (X) 5 j = xTable 5 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_6 (j : Fin 24) : (X) 6 j = xTable 6 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_7 (j : Fin 24) : (X) 7 j = xTable 7 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_8 (j : Fin 24) : (X) 8 j = xTable 8 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_9 (j : Fin 24) : (X) 9 j = xTable 9 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_10 (j : Fin 24) : (X) 10 j = xTable 10 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_11 (j : Fin 24) : (X) 11 j = xTable 11 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_12 (j : Fin 24) : (X) 12 j = xTable 12 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_13 (j : Fin 24) : (X) 13 j = xTable 13 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_14 (j : Fin 24) : (X) 14 j = xTable 14 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_15 (j : Fin 24) : (X) 15 j = xTable 15 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_16 (j : Fin 24) : (X) 16 j = xTable 16 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_17 (j : Fin 24) : (X) 17 j = xTable 17 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_18 (j : Fin 24) : (X) 18 j = xTable 18 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_19 (j : Fin 24) : (X) 19 j = xTable 19 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_20 (j : Fin 24) : (X) 20 j = xTable 20 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_21 (j : Fin 24) : (X) 21 j = xTable 21 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_22 (j : Fin 24) : (X) 22 j = xTable 22 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_row_23 (j : Fin 24) : (X) 23 j = xTable 23 j := by
  fin_cases j <;> norm_num [xTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem xTable_literal : X = xTable := by
  ext i j
  fin_cases i
  · exact xTable_row_0 j
  · exact xTable_row_1 j
  · exact xTable_row_2 j
  · exact xTable_row_3 j
  · exact xTable_row_4 j
  · exact xTable_row_5 j
  · exact xTable_row_6 j
  · exact xTable_row_7 j
  · exact xTable_row_8 j
  · exact xTable_row_9 j
  · exact xTable_row_10 j
  · exact xTable_row_11 j
  · exact xTable_row_12 j
  · exact xTable_row_13 j
  · exact xTable_row_14 j
  · exact xTable_row_15 j
  · exact xTable_row_16 j
  · exact xTable_row_17 j
  · exact xTable_row_18 j
  · exact xTable_row_19 j
  · exact xTable_row_20 j
  · exact xTable_row_21 j
  · exact xTable_row_22 j
  · exact xTable_row_23 j

theorem yTable_row_0 (j : Fin 24) : (Y) 0 j = yTable 0 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_1 (j : Fin 24) : (Y) 1 j = yTable 1 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_2 (j : Fin 24) : (Y) 2 j = yTable 2 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_3 (j : Fin 24) : (Y) 3 j = yTable 3 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_4 (j : Fin 24) : (Y) 4 j = yTable 4 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_5 (j : Fin 24) : (Y) 5 j = yTable 5 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_6 (j : Fin 24) : (Y) 6 j = yTable 6 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_7 (j : Fin 24) : (Y) 7 j = yTable 7 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_8 (j : Fin 24) : (Y) 8 j = yTable 8 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_9 (j : Fin 24) : (Y) 9 j = yTable 9 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_10 (j : Fin 24) : (Y) 10 j = yTable 10 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_11 (j : Fin 24) : (Y) 11 j = yTable 11 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_12 (j : Fin 24) : (Y) 12 j = yTable 12 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_13 (j : Fin 24) : (Y) 13 j = yTable 13 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_14 (j : Fin 24) : (Y) 14 j = yTable 14 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_15 (j : Fin 24) : (Y) 15 j = yTable 15 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_16 (j : Fin 24) : (Y) 16 j = yTable 16 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_17 (j : Fin 24) : (Y) 17 j = yTable 17 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_18 (j : Fin 24) : (Y) 18 j = yTable 18 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_19 (j : Fin 24) : (Y) 19 j = yTable 19 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_20 (j : Fin 24) : (Y) 20 j = yTable 20 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_21 (j : Fin 24) : (Y) 21 j = yTable 21 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_22 (j : Fin 24) : (Y) 22 j = yTable 22 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_row_23 (j : Fin 24) : (Y) 23 j = yTable 23 j := by
  fin_cases j <;> norm_num [yTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem yTable_literal : Y = yTable := by
  ext i j
  fin_cases i
  · exact yTable_row_0 j
  · exact yTable_row_1 j
  · exact yTable_row_2 j
  · exact yTable_row_3 j
  · exact yTable_row_4 j
  · exact yTable_row_5 j
  · exact yTable_row_6 j
  · exact yTable_row_7 j
  · exact yTable_row_8 j
  · exact yTable_row_9 j
  · exact yTable_row_10 j
  · exact yTable_row_11 j
  · exact yTable_row_12 j
  · exact yTable_row_13 j
  · exact yTable_row_14 j
  · exact yTable_row_15 j
  · exact yTable_row_16 j
  · exact yTable_row_17 j
  · exact yTable_row_18 j
  · exact yTable_row_19 j
  · exact yTable_row_20 j
  · exact yTable_row_21 j
  · exact yTable_row_22 j
  · exact yTable_row_23 j

theorem lTable_row_0 (j : Fin 24) : (L) 0 j = lTable 0 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_1 (j : Fin 24) : (L) 1 j = lTable 1 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_2 (j : Fin 24) : (L) 2 j = lTable 2 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_3 (j : Fin 24) : (L) 3 j = lTable 3 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_4 (j : Fin 24) : (L) 4 j = lTable 4 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_5 (j : Fin 24) : (L) 5 j = lTable 5 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_6 (j : Fin 24) : (L) 6 j = lTable 6 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_7 (j : Fin 24) : (L) 7 j = lTable 7 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_8 (j : Fin 24) : (L) 8 j = lTable 8 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_9 (j : Fin 24) : (L) 9 j = lTable 9 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_10 (j : Fin 24) : (L) 10 j = lTable 10 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_11 (j : Fin 24) : (L) 11 j = lTable 11 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_12 (j : Fin 24) : (L) 12 j = lTable 12 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_13 (j : Fin 24) : (L) 13 j = lTable 13 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_14 (j : Fin 24) : (L) 14 j = lTable 14 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_15 (j : Fin 24) : (L) 15 j = lTable 15 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_16 (j : Fin 24) : (L) 16 j = lTable 16 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_17 (j : Fin 24) : (L) 17 j = lTable 17 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_18 (j : Fin 24) : (L) 18 j = lTable 18 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_19 (j : Fin 24) : (L) 19 j = lTable 19 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_20 (j : Fin 24) : (L) 20 j = lTable 20 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_21 (j : Fin 24) : (L) 21 j = lTable 21 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_22 (j : Fin 24) : (L) 22 j = lTable 22 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_row_23 (j : Fin 24) : (L) 23 j = lTable 23 j := by
  fin_cases j <;> norm_num [lTable, kr, Kmat0, Kmat1, Kmat2, Nx, Nw, X, Y, L, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem lTable_literal : L = lTable := by
  ext i j
  fin_cases i
  · exact lTable_row_0 j
  · exact lTable_row_1 j
  · exact lTable_row_2 j
  · exact lTable_row_3 j
  · exact lTable_row_4 j
  · exact lTable_row_5 j
  · exact lTable_row_6 j
  · exact lTable_row_7 j
  · exact lTable_row_8 j
  · exact lTable_row_9 j
  · exact lTable_row_10 j
  · exact lTable_row_11 j
  · exact lTable_row_12 j
  · exact lTable_row_13 j
  · exact lTable_row_14 j
  · exact lTable_row_15 j
  · exact lTable_row_16 j
  · exact lTable_row_17 j
  · exact lTable_row_18 j
  · exact lTable_row_19 j
  · exact lTable_row_20 j
  · exact lTable_row_21 j
  · exact lTable_row_22 j
  · exact lTable_row_23 j
end CPhysMeridianPotentialLowerBound161
