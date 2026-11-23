import CPhysZeroCertificateBasis163
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open scoped Matrix
namespace CPhysZeroSparseXYTables171
open KWCPhys363 CPhysZeroCertificateBasis163

abbrev Mat24Z := Matrix (Fin 24) (Fin 24) ℤ
noncomputable def krIdentityZ (B : Matrix (Fin 8) (Fin 8) ℤ) : Mat24Z :=
  fun i k => B (slot i) (slot k) * (if fibre i = fibre k then 1 else 0)
noncomputable def XZ : Mat24Z := krIdentityZ NxZ
noncomputable def YZ : Mat24Z := krIdentityZ NwZ

theorem krIdentity_cast (B : Matrix (Fin 8) (Fin 8) ℤ) :
    kr (B.map (Int.cast : ℤ → ℝ)) 1 = (krIdentityZ B).map Int.cast := by
  ext i k
  simp only [kr, krIdentityZ, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem X_cast : X = XZ.map (Int.cast : ℤ → ℝ) := by
  rw [X, Nx_cast, krIdentity_cast]
  rfl
theorem Y_cast : Y = YZ.map (Int.cast : ℤ → ℝ) := by
  rw [Y, Nw_cast, krIdentity_cast]
  rfl

-- First discriminator: slot > 0, off support, and the last valid index.
theorem integer_fixture_X3 : XZ 3 18 = 1 := by decide +kernel
theorem integer_fixture_X3_zero : XZ 3 19 = 0 := by decide +kernel
theorem integer_fixture_X23 : XZ 23 14 = 1 := by decide +kernel
theorem integer_fixture_Y3 : YZ 3 9 = -1 := by decide +kernel
theorem integer_fixture_Y23 : YZ 23 17 = 1 := by decide +kernel
theorem integer_fixture_Y23_zero : YZ 23 16 = 0 := by decide +kernel

noncomputable def tabXZ : Mat24Z := fun i k =>
      match i.val, k.val with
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

noncomputable def tabXR : Mat24 := fun i k =>
      match i.val, k.val with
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

theorem XZ_eq_table : XZ = tabXZ := by decide +kernel

theorem cast_neg_one_real : (((-1 : ℤ) : ℝ)) = -1 := by
  simp only [Int.cast_neg, Int.cast_one]

theorem tabX_cast_row_0 (k : Fin 24) :
    (tabXZ 0 k : ℝ) = tabXR 0 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabX_cast_row_1 (k : Fin 24) :
    (tabXZ 1 k : ℝ) = tabXR 1 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabX_cast_row_2 (k : Fin 24) :
    (tabXZ 2 k : ℝ) = tabXR 2 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabX_cast_row_3 (k : Fin 24) :
    (tabXZ 3 k : ℝ) = tabXR 3 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabX_cast_row_4 (k : Fin 24) :
    (tabXZ 4 k : ℝ) = tabXR 4 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabX_cast_row_5 (k : Fin 24) :
    (tabXZ 5 k : ℝ) = tabXR 5 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabX_cast_row_6 (k : Fin 24) :
    (tabXZ 6 k : ℝ) = tabXR 6 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabX_cast_row_7 (k : Fin 24) :
    (tabXZ 7 k : ℝ) = tabXR 7 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabX_cast_row_8 (k : Fin 24) :
    (tabXZ 8 k : ℝ) = tabXR 8 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabX_cast_row_9 (k : Fin 24) :
    (tabXZ 9 k : ℝ) = tabXR 9 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabX_cast_row_10 (k : Fin 24) :
    (tabXZ 10 k : ℝ) = tabXR 10 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabX_cast_row_11 (k : Fin 24) :
    (tabXZ 11 k : ℝ) = tabXR 11 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabX_cast_row_12 (k : Fin 24) :
    (tabXZ 12 k : ℝ) = tabXR 12 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabX_cast_row_13 (k : Fin 24) :
    (tabXZ 13 k : ℝ) = tabXR 13 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabX_cast_row_14 (k : Fin 24) :
    (tabXZ 14 k : ℝ) = tabXR 14 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabX_cast_row_15 (k : Fin 24) :
    (tabXZ 15 k : ℝ) = tabXR 15 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabX_cast_row_16 (k : Fin 24) :
    (tabXZ 16 k : ℝ) = tabXR 16 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabX_cast_row_17 (k : Fin 24) :
    (tabXZ 17 k : ℝ) = tabXR 17 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabX_cast_row_18 (k : Fin 24) :
    (tabXZ 18 k : ℝ) = tabXR 18 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabX_cast_row_19 (k : Fin 24) :
    (tabXZ 19 k : ℝ) = tabXR 19 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabX_cast_row_20 (k : Fin 24) :
    (tabXZ 20 k : ℝ) = tabXR 20 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabX_cast_row_21 (k : Fin 24) :
    (tabXZ 21 k : ℝ) = tabXR 21 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabX_cast_row_22 (k : Fin 24) :
    (tabXZ 22 k : ℝ) = tabXR 22 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabX_cast_row_23 (k : Fin 24) :
    (tabXZ 23 k : ℝ) = tabXR 23 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabX_cast : tabXZ.map (Int.cast : ℤ → ℝ) = tabXR := by
  funext i k
  change (tabXZ i k : ℝ) = tabXR i k
  fin_cases i
  · exact tabX_cast_row_0 k
  · exact tabX_cast_row_1 k
  · exact tabX_cast_row_2 k
  · exact tabX_cast_row_3 k
  · exact tabX_cast_row_4 k
  · exact tabX_cast_row_5 k
  · exact tabX_cast_row_6 k
  · exact tabX_cast_row_7 k
  · exact tabX_cast_row_8 k
  · exact tabX_cast_row_9 k
  · exact tabX_cast_row_10 k
  · exact tabX_cast_row_11 k
  · exact tabX_cast_row_12 k
  · exact tabX_cast_row_13 k
  · exact tabX_cast_row_14 k
  · exact tabX_cast_row_15 k
  · exact tabX_cast_row_16 k
  · exact tabX_cast_row_17 k
  · exact tabX_cast_row_18 k
  · exact tabX_cast_row_19 k
  · exact tabX_cast_row_20 k
  · exact tabX_cast_row_21 k
  · exact tabX_cast_row_22 k
  · exact tabX_cast_row_23 k

theorem X_eq_table : X = tabXR := by
  rw [X_cast, XZ_eq_table, tabX_cast]

noncomputable def tabYZ : Mat24Z := fun i k =>
      match i.val, k.val with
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

noncomputable def tabYR : Mat24 := fun i k =>
      match i.val, k.val with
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

theorem YZ_eq_table : YZ = tabYZ := by decide +kernel

theorem tabY_cast_row_0 (k : Fin 24) :
    (tabYZ 0 k : ℝ) = tabYR 0 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabY_cast_row_1 (k : Fin 24) :
    (tabYZ 1 k : ℝ) = tabYR 1 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabY_cast_row_2 (k : Fin 24) :
    (tabYZ 2 k : ℝ) = tabYR 2 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabY_cast_row_3 (k : Fin 24) :
    (tabYZ 3 k : ℝ) = tabYR 3 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabY_cast_row_4 (k : Fin 24) :
    (tabYZ 4 k : ℝ) = tabYR 4 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabY_cast_row_5 (k : Fin 24) :
    (tabYZ 5 k : ℝ) = tabYR 5 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabY_cast_row_6 (k : Fin 24) :
    (tabYZ 6 k : ℝ) = tabYR 6 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabY_cast_row_7 (k : Fin 24) :
    (tabYZ 7 k : ℝ) = tabYR 7 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabY_cast_row_8 (k : Fin 24) :
    (tabYZ 8 k : ℝ) = tabYR 8 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabY_cast_row_9 (k : Fin 24) :
    (tabYZ 9 k : ℝ) = tabYR 9 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabY_cast_row_10 (k : Fin 24) :
    (tabYZ 10 k : ℝ) = tabYR 10 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabY_cast_row_11 (k : Fin 24) :
    (tabYZ 11 k : ℝ) = tabYR 11 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabY_cast_row_12 (k : Fin 24) :
    (tabYZ 12 k : ℝ) = tabYR 12 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabY_cast_row_13 (k : Fin 24) :
    (tabYZ 13 k : ℝ) = tabYR 13 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabY_cast_row_14 (k : Fin 24) :
    (tabYZ 14 k : ℝ) = tabYR 14 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabY_cast_row_15 (k : Fin 24) :
    (tabYZ 15 k : ℝ) = tabYR 15 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabY_cast_row_16 (k : Fin 24) :
    (tabYZ 16 k : ℝ) = tabYR 16 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabY_cast_row_17 (k : Fin 24) :
    (tabYZ 17 k : ℝ) = tabYR 17 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact cast_neg_one_real

theorem tabY_cast_row_18 (k : Fin 24) :
    (tabYZ 18 k : ℝ) = tabYR 18 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabY_cast_row_19 (k : Fin 24) :
    (tabYZ 19 k : ℝ) = tabYR 19 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabY_cast_row_20 (k : Fin 24) :
    (tabYZ 20 k : ℝ) = tabYR 20 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabY_cast_row_21 (k : Fin 24) :
    (tabYZ 21 k : ℝ) = tabYR 21 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabY_cast_row_22 (k : Fin 24) :
    (tabYZ 22 k : ℝ) = tabYR 22 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabY_cast_row_23 (k : Fin 24) :
    (tabYZ 23 k : ℝ) = tabYR 23 k := by
  fin_cases k <;> first | exact Int.cast_zero | exact Int.cast_one

theorem tabY_cast : tabYZ.map (Int.cast : ℤ → ℝ) = tabYR := by
  funext i k
  change (tabYZ i k : ℝ) = tabYR i k
  fin_cases i
  · exact tabY_cast_row_0 k
  · exact tabY_cast_row_1 k
  · exact tabY_cast_row_2 k
  · exact tabY_cast_row_3 k
  · exact tabY_cast_row_4 k
  · exact tabY_cast_row_5 k
  · exact tabY_cast_row_6 k
  · exact tabY_cast_row_7 k
  · exact tabY_cast_row_8 k
  · exact tabY_cast_row_9 k
  · exact tabY_cast_row_10 k
  · exact tabY_cast_row_11 k
  · exact tabY_cast_row_12 k
  · exact tabY_cast_row_13 k
  · exact tabY_cast_row_14 k
  · exact tabY_cast_row_15 k
  · exact tabY_cast_row_16 k
  · exact tabY_cast_row_17 k
  · exact tabY_cast_row_18 k
  · exact tabY_cast_row_19 k
  · exact tabY_cast_row_20 k
  · exact tabY_cast_row_21 k
  · exact tabY_cast_row_22 k
  · exact tabY_cast_row_23 k

theorem Y_eq_table : Y = tabYR := by
  rw [Y_cast, YZ_eq_table, tabY_cast]

theorem literal_X_table :
    let tabX : Mat24 := fun i k =>
      match i.val, k.val with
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
      | _, _ => 0;
    X = tabX := by
  change X = tabXR
  exact X_eq_table

theorem literal_Y_table :
    let tabY : Mat24 := fun i k =>
      match i.val, k.val with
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
      | _, _ => 0;
    Y = tabY := by
  change Y = tabYR
  exact Y_eq_table
end CPhysZeroSparseXYTables171
