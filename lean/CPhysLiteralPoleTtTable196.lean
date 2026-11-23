import CPhysZeroCertificateBasis163
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open scoped Matrix
open KWCPhys363
namespace CPhysLiteralPoleTtTable196
noncomputable def literalTable : Mat24 := fun i k =>
      match i.val, k.val with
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

theorem row00 (k : Fin 24) : kr Kmat2 adT (0 : Fin 24) k = literalTable 0 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row01 (k : Fin 24) : kr Kmat2 adT (1 : Fin 24) k = literalTable 1 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row02 (k : Fin 24) : kr Kmat2 adT (2 : Fin 24) k = literalTable 2 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row03 (k : Fin 24) : kr Kmat2 adT (3 : Fin 24) k = literalTable 3 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row04 (k : Fin 24) : kr Kmat2 adT (4 : Fin 24) k = literalTable 4 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row05 (k : Fin 24) : kr Kmat2 adT (5 : Fin 24) k = literalTable 5 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row06 (k : Fin 24) : kr Kmat2 adT (6 : Fin 24) k = literalTable 6 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row07 (k : Fin 24) : kr Kmat2 adT (7 : Fin 24) k = literalTable 7 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row08 (k : Fin 24) : kr Kmat2 adT (8 : Fin 24) k = literalTable 8 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row09 (k : Fin 24) : kr Kmat2 adT (9 : Fin 24) k = literalTable 9 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row10 (k : Fin 24) : kr Kmat2 adT (10 : Fin 24) k = literalTable 10 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row11 (k : Fin 24) : kr Kmat2 adT (11 : Fin 24) k = literalTable 11 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row12 (k : Fin 24) : kr Kmat2 adT (12 : Fin 24) k = literalTable 12 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row13 (k : Fin 24) : kr Kmat2 adT (13 : Fin 24) k = literalTable 13 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row14 (k : Fin 24) : kr Kmat2 adT (14 : Fin 24) k = literalTable 14 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row15 (k : Fin 24) : kr Kmat2 adT (15 : Fin 24) k = literalTable 15 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row16 (k : Fin 24) : kr Kmat2 adT (16 : Fin 24) k = literalTable 16 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row17 (k : Fin 24) : kr Kmat2 adT (17 : Fin 24) k = literalTable 17 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row18 (k : Fin 24) : kr Kmat2 adT (18 : Fin 24) k = literalTable 18 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row19 (k : Fin 24) : kr Kmat2 adT (19 : Fin 24) k = literalTable 19 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row20 (k : Fin 24) : kr Kmat2 adT (20 : Fin 24) k = literalTable 20 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row21 (k : Fin 24) : kr Kmat2 adT (21 : Fin 24) k = literalTable 21 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row22 (k : Fin 24) : kr Kmat2 adT (22 : Fin 24) k = literalTable 22 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem row23 (k : Fin 24) : kr Kmat2 adT (23 : Fin 24) k = literalTable 23 k := by
  fin_cases k <;> norm_num [literalTable, kr, Kmat2, signedMatrix, slot, fibre, adT, Matrix.cons_val, Fin.coe_ofNat_eq_mod, Fin.ext_iff]

theorem literal_Tt_table :
    let tabTt : Mat24 := fun i k =>
      match i.val, k.val with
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
      | _, _ => 0;
    kr Kmat2 adT = tabTt := by
  intro tabTt
  change kr Kmat2 adT = literalTable
  ext i k
  fin_cases i
  exact row00 k
  exact row01 k
  exact row02 k
  exact row03 k
  exact row04 k
  exact row05 k
  exact row06 k
  exact row07 k
  exact row08 k
  exact row09 k
  exact row10 k
  exact row11 k
  exact row12 k
  exact row13 k
  exact row14 k
  exact row15 k
  exact row16 k
  exact row17 k
  exact row18 k
  exact row19 k
  exact row20 k
  exact row21 k
  exact row22 k
  exact row23 k

end CPhysLiteralPoleTtTable196
