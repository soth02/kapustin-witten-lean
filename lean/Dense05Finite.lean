import CPhysUnit557ModeBlockCompression275
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense05
noncomputable def jTab : Mat8 := ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0]]
theorem j_table : j = jTab := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact KWCPhysFrame007.j_entry0_0
  · exact KWCPhysFrame007.j_entry0_1
  · exact KWCPhysFrame007.j_entry0_2
  · exact KWCPhysFrame007.j_entry0_3
  · exact KWCPhysFrame007.j_entry0_4
  · exact KWCPhysFrame007.j_entry0_5
  · exact KWCPhysFrame007.j_entry0_6
  · exact KWCPhysFrame007.j_entry0_7
  · exact KWCPhysFrame007.j_entry1_0
  · exact KWCPhysFrame007.j_entry1_1
  · exact KWCPhysFrame007.j_entry1_2
  · exact KWCPhysFrame007.j_entry1_3
  · exact KWCPhysFrame007.j_entry1_4
  · exact KWCPhysFrame007.j_entry1_5
  · exact KWCPhysFrame007.j_entry1_6
  · exact KWCPhysFrame007.j_entry1_7
  · exact KWCPhysFrame007.j_entry2_0
  · exact KWCPhysFrame007.j_entry2_1
  · exact KWCPhysFrame007.j_entry2_2
  · exact KWCPhysFrame007.j_entry2_3
  · exact KWCPhysFrame007.j_entry2_4
  · exact KWCPhysFrame007.j_entry2_5
  · exact KWCPhysFrame007.j_entry2_6
  · exact KWCPhysFrame007.j_entry2_7
  · exact KWCPhysFrame007.j_entry3_0
  · exact KWCPhysFrame007.j_entry3_1
  · exact KWCPhysFrame007.j_entry3_2
  · exact KWCPhysFrame007.j_entry3_3
  · exact KWCPhysFrame007.j_entry3_4
  · exact KWCPhysFrame007.j_entry3_5
  · exact KWCPhysFrame007.j_entry3_6
  · exact KWCPhysFrame007.j_entry3_7
  · exact KWCPhysFrame007.j_entry4_0
  · exact KWCPhysFrame007.j_entry4_1
  · exact KWCPhysFrame007.j_entry4_2
  · exact KWCPhysFrame007.j_entry4_3
  · exact KWCPhysFrame007.j_entry4_4
  · exact KWCPhysFrame007.j_entry4_5
  · exact KWCPhysFrame007.j_entry4_6
  · exact KWCPhysFrame007.j_entry4_7
  · exact KWCPhysFrame007.j_entry5_0
  · exact KWCPhysFrame007.j_entry5_1
  · exact KWCPhysFrame007.j_entry5_2
  · exact KWCPhysFrame007.j_entry5_3
  · exact KWCPhysFrame007.j_entry5_4
  · exact KWCPhysFrame007.j_entry5_5
  · exact KWCPhysFrame007.j_entry5_6
  · exact KWCPhysFrame007.j_entry5_7
  · exact KWCPhysFrame007.j_entry6_0
  · exact KWCPhysFrame007.j_entry6_1
  · exact KWCPhysFrame007.j_entry6_2
  · exact KWCPhysFrame007.j_entry6_3
  · exact KWCPhysFrame007.j_entry6_4
  · exact KWCPhysFrame007.j_entry6_5
  · exact KWCPhysFrame007.j_entry6_6
  · exact KWCPhysFrame007.j_entry6_7
  · exact KWCPhysFrame007.j_entry7_0
  · exact KWCPhysFrame007.j_entry7_1
  · exact KWCPhysFrame007.j_entry7_2
  · exact KWCPhysFrame007.j_entry7_3
  · exact KWCPhysFrame007.j_entry7_4
  · exact KWCPhysFrame007.j_entry7_5
  · exact KWCPhysFrame007.j_entry7_6
  · exact KWCPhysFrame007.j_entry7_7
noncomputable def gZ : Matrix (Fin 24) (Fin 24) ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]]
noncomputable def liftZ (A : Matrix (Fin 24) (Fin 24) ℤ) : Mat24 := fun i j => (A i j : ℝ)
theorem liftZ_mul (A B : Matrix (Fin 24) (Fin 24) ℤ) : liftZ (A * B) = liftZ A * liftZ B := by
  ext i j
  simp [liftZ, Matrix.mul_apply]
set_option maxHeartbeats 800000 in
theorem G_row_0 (j : Fin 24) : G 0 j = ((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_1 (j : Fin 24) : G 1 j = ((![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_2 (j : Fin 24) : G 2 j = ((![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_3 (j : Fin 24) : G 3 j = ((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_4 (j : Fin 24) : G 4 j = ((![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_5 (j : Fin 24) : G 5 j = ((![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_6 (j : Fin 24) : G 6 j = ((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_7 (j : Fin 24) : G 7 j = ((![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_8 (j : Fin 24) : G 8 j = ((![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_9 (j : Fin 24) : G 9 j = ((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_10 (j : Fin 24) : G 10 j = ((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_11 (j : Fin 24) : G 11 j = ((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_12 (j : Fin 24) : G 12 j = ((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_13 (j : Fin 24) : G 13 j = ((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_14 (j : Fin 24) : G 14 j = ((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_15 (j : Fin 24) : G 15 j = ((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_16 (j : Fin 24) : G 16 j = ((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_17 (j : Fin 24) : G 17 j = ((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_18 (j : Fin 24) : G 18 j = ((![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_19 (j : Fin 24) : G 19 j = ((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_20 (j : Fin 24) : G 20 j = ((![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_21 (j : Fin 24) : G 21 j = ((![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_22 (j : Fin 24) : G 22 j = ((![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
set_option maxHeartbeats 800000 in
theorem G_row_23 (j : Fin 24) : G 23 j = ((![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] j : ℤ) : ℝ) := by
  fin_cases j <;> norm_num [G, L, kr, slot, fibre, j_table, jTab, adT, Fin.coe_ofNat_eq_mod, Matrix.one_apply, Fin.ext_iff]
theorem G_table : G = liftZ gZ := by
  ext i j
  fin_cases i
  · exact G_row_0 j
  · exact G_row_1 j
  · exact G_row_2 j
  · exact G_row_3 j
  · exact G_row_4 j
  · exact G_row_5 j
  · exact G_row_6 j
  · exact G_row_7 j
  · exact G_row_8 j
  · exact G_row_9 j
  · exact G_row_10 j
  · exact G_row_11 j
  · exact G_row_12 j
  · exact G_row_13 j
  · exact G_row_14 j
  · exact G_row_15 j
  · exact G_row_16 j
  · exact G_row_17 j
  · exact G_row_18 j
  · exact G_row_19 j
  · exact G_row_20 j
  · exact G_row_21 j
  · exact G_row_22 j
  · exact G_row_23 j
noncomputable def g2Z : Matrix (Fin 24) (Fin 24) ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2], ![0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0], ![0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2]]
noncomputable def g3Z : Matrix (Fin 24) (Fin 24) ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0], ![0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4], ![0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0]]
noncomputable def g4Z : Matrix (Fin 24) (Fin 24) ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8], ![0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0], ![0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem g2_table : gZ * gZ = g2Z := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem g3_table : g2Z * gZ = g3Z := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem g4_table : g2Z * g2Z = g4Z := by decide +kernel
theorem G2_table : G * G = liftZ g2Z := by
  rw [G_table, ← liftZ_mul, g2_table]
theorem G3_table : (G * G) * G = liftZ g3Z := by
  rw [G2_table, G_table, ← liftZ_mul, g3_table]
theorem G4_table : (G * G) * (G * G) = liftZ g4Z := by
  rw [G2_table, ← liftZ_mul, g4_table]
end Dense05
