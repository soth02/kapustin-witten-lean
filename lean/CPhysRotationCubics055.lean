import CPhysData
import CPhysFrame007

set_option autoImplicit false
open scoped Matrix
open KWCPhys363 KWCPhysFrame007
namespace CPhysRotationCubics055

/-- Literal table derived from the accepted 64 entries, without unfolding Nx or Kmat. -/
theorem j_table : KWCPhys363.j = ![![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0]] := by
  ext i k
  fin_cases i <;> fin_cases k
  · exact j_entry0_0
  · exact j_entry0_1
  · exact j_entry0_2
  · exact j_entry0_3
  · exact j_entry0_4
  · exact j_entry0_5
  · exact j_entry0_6
  · exact j_entry0_7
  · exact j_entry1_0
  · exact j_entry1_1
  · exact j_entry1_2
  · exact j_entry1_3
  · exact j_entry1_4
  · exact j_entry1_5
  · exact j_entry1_6
  · exact j_entry1_7
  · exact j_entry2_0
  · exact j_entry2_1
  · exact j_entry2_2
  · exact j_entry2_3
  · exact j_entry2_4
  · exact j_entry2_5
  · exact j_entry2_6
  · exact j_entry2_7
  · exact j_entry3_0
  · exact j_entry3_1
  · exact j_entry3_2
  · exact j_entry3_3
  · exact j_entry3_4
  · exact j_entry3_5
  · exact j_entry3_6
  · exact j_entry3_7
  · exact j_entry4_0
  · exact j_entry4_1
  · exact j_entry4_2
  · exact j_entry4_3
  · exact j_entry4_4
  · exact j_entry4_5
  · exact j_entry4_6
  · exact j_entry4_7
  · exact j_entry5_0
  · exact j_entry5_1
  · exact j_entry5_2
  · exact j_entry5_3
  · exact j_entry5_4
  · exact j_entry5_5
  · exact j_entry5_6
  · exact j_entry5_7
  · exact j_entry6_0
  · exact j_entry6_1
  · exact j_entry6_2
  · exact j_entry6_3
  · exact j_entry6_4
  · exact j_entry6_5
  · exact j_entry6_6
  · exact j_entry6_7
  · exact j_entry7_0
  · exact j_entry7_1
  · exact j_entry7_2
  · exact j_entry7_3
  · exact j_entry7_4
  · exact j_entry7_5
  · exact j_entry7_6
  · exact j_entry7_7

theorem j_cube : KWCPhys363.j ^ 3 = -KWCPhys363.j := by
  rw [j_table]
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.cons_val_zero', Matrix.cons_val_succ']

theorem adT_cube : KWCPhys363.adT ^ 3 = -KWCPhys363.adT := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [adT, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.cons_val_zero', Matrix.cons_val_succ']

theorem slot_factor_cube :
    (KWCPhys363.G - KWCPhys363.L) ^ 3 =
      -(KWCPhys363.G - KWCPhys363.L) := by
  rw [show G - L = kr j 1 by simp [G]]
  calc
    (kr j 1) ^ 3 = kr (j ^ 3) 1 := by simp [pow_succ, kr_mul]
    _ = -kr j 1 := by rw [j_cube, kr_neg_left]

theorem fibre_factor_cube : KWCPhys363.L ^ 3 = -KWCPhys363.L := by
  change (kr 1 adT) ^ 3 = -kr 1 adT
  calc
    (kr 1 adT) ^ 3 = kr 1 (adT ^ 3) := by simp [pow_succ, kr_mul]
    _ = -kr 1 adT := by rw [adT_cube, kr_neg_right]

end CPhysRotationCubics055
