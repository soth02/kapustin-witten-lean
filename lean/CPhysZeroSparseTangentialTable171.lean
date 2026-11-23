import CPhysZeroCertificateBasis163
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open scoped Matrix
namespace CPhysZeroSparseTangentialTable171
open KWCPhys363

open CPhysZeroCertificateBasis163
noncomputable def adXfZ : Matrix (Fin 3) (Fin 3) Int :=
  ![![0,0,1], ![0,0,0], ![-1,0,0]]
noncomputable def adYfZ : Matrix (Fin 3) (Fin 3) Int :=
  ![![0,-1,0], ![1,0,0], ![0,0,0]]

theorem adXf_cast (a b : Fin 3) : adXf a b = ((adXfZ a b : Int) : Real) := by
  fin_cases a <;> fin_cases b <;> simp [adXf, adXfZ]
theorem adYf_cast (a b : Fin 3) : adYf a b = ((adYfZ a b : Int) : Real) := by
  fin_cases a <;> fin_cases b <;> simp [adYf, adYfZ]

noncomputable def TxZ : Matrix (Fin 24) (Fin 24) Int := fun i k =>
  K0Z (slot i) (slot k) * adXfZ (fibre i) (fibre k) +
    K1Z (slot i) (slot k) * adYfZ (fibre i) (fibre k)

theorem packed_last : (slot 23).val = 7 /\ (fibre 23).val = 2 := by decide
theorem integer_discriminator :
    TxZ 0 7 = 1 /\ TxZ 0 23 = 1 /\ TxZ 23 0 = 1 /\
    TxZ 23 23 = 0 /\ TxZ 6 5 = -1 := by decide +kernel

theorem Tx_cast : kr Kmat0 adXf + kr Kmat1 adYf = TxZ.map (Int.cast : Int -> Real) := by
  ext i k
  rw [K0_cast, K1_cast]
  simp only [kr, Matrix.add_apply, Matrix.map_apply, TxZ, adXf_cast, adYf_cast,
    Int.cast_add, Int.cast_mul]

noncomputable def tabTxZ : Matrix (Fin 24) (Fin 24) Int := fun i k =>
  match i.val, k.val with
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

theorem TxZ_eq_table : TxZ = tabTxZ := by decide +kernel


noncomputable def tabTxR : Mat24 := fun i k =>
  match i.val, k.val with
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

theorem table_cast_row_0 (k : Fin 24) :
    ((tabTxZ 0 k : Int) : Real) = tabTxR 0 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_1 (k : Fin 24) :
    ((tabTxZ 1 k : Int) : Real) = tabTxR 1 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_2 (k : Fin 24) :
    ((tabTxZ 2 k : Int) : Real) = tabTxR 2 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_3 (k : Fin 24) :
    ((tabTxZ 3 k : Int) : Real) = tabTxR 3 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_4 (k : Fin 24) :
    ((tabTxZ 4 k : Int) : Real) = tabTxR 4 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_5 (k : Fin 24) :
    ((tabTxZ 5 k : Int) : Real) = tabTxR 5 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_6 (k : Fin 24) :
    ((tabTxZ 6 k : Int) : Real) = tabTxR 6 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_7 (k : Fin 24) :
    ((tabTxZ 7 k : Int) : Real) = tabTxR 7 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_8 (k : Fin 24) :
    ((tabTxZ 8 k : Int) : Real) = tabTxR 8 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_9 (k : Fin 24) :
    ((tabTxZ 9 k : Int) : Real) = tabTxR 9 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_10 (k : Fin 24) :
    ((tabTxZ 10 k : Int) : Real) = tabTxR 10 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_11 (k : Fin 24) :
    ((tabTxZ 11 k : Int) : Real) = tabTxR 11 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_12 (k : Fin 24) :
    ((tabTxZ 12 k : Int) : Real) = tabTxR 12 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_13 (k : Fin 24) :
    ((tabTxZ 13 k : Int) : Real) = tabTxR 13 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_14 (k : Fin 24) :
    ((tabTxZ 14 k : Int) : Real) = tabTxR 14 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_15 (k : Fin 24) :
    ((tabTxZ 15 k : Int) : Real) = tabTxR 15 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_16 (k : Fin 24) :
    ((tabTxZ 16 k : Int) : Real) = tabTxR 16 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_17 (k : Fin 24) :
    ((tabTxZ 17 k : Int) : Real) = tabTxR 17 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_18 (k : Fin 24) :
    ((tabTxZ 18 k : Int) : Real) = tabTxR 18 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_19 (k : Fin 24) :
    ((tabTxZ 19 k : Int) : Real) = tabTxR 19 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_20 (k : Fin 24) :
    ((tabTxZ 20 k : Int) : Real) = tabTxR 20 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_21 (k : Fin 24) :
    ((tabTxZ 21 k : Int) : Real) = tabTxR 21 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_22 (k : Fin 24) :
    ((tabTxZ 22 k : Int) : Real) = tabTxR 22 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast_row_23 (k : Fin 24) :
    ((tabTxZ 23 k : Int) : Real) = tabTxR 23 k := by
  fin_cases k <;> norm_num [tabTxZ, tabTxR]

theorem table_cast : tabTxZ.map (Int.cast : Int -> Real) = tabTxR := by
  ext i k
  change ((tabTxZ i k : Int) : Real) = tabTxR i k
  fin_cases i
  · exact table_cast_row_0 k
  · exact table_cast_row_1 k
  · exact table_cast_row_2 k
  · exact table_cast_row_3 k
  · exact table_cast_row_4 k
  · exact table_cast_row_5 k
  · exact table_cast_row_6 k
  · exact table_cast_row_7 k
  · exact table_cast_row_8 k
  · exact table_cast_row_9 k
  · exact table_cast_row_10 k
  · exact table_cast_row_11 k
  · exact table_cast_row_12 k
  · exact table_cast_row_13 k
  · exact table_cast_row_14 k
  · exact table_cast_row_15 k
  · exact table_cast_row_16 k
  · exact table_cast_row_17 k
  · exact table_cast_row_18 k
  · exact table_cast_row_19 k
  · exact table_cast_row_20 k
  · exact table_cast_row_21 k
  · exact table_cast_row_22 k
  · exact table_cast_row_23 k

theorem literal_Tx_table :
    let tabTx : Mat24 := fun i k =>
      match i.val, k.val with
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
      | _, _ => 0;
    kr Kmat0 adXf + kr Kmat1 adYf = tabTx := by
  change kr Kmat0 adXf + kr Kmat1 adYf = tabTxR
  rw [Tx_cast, TxZ_eq_table, table_cast]

end CPhysZeroSparseTangentialTable171
