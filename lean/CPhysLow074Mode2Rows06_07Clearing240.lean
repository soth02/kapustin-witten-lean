import CPhysLow074Mode2Rows06_07PortAlgebra240
import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows06_07Clearing240
theorem jrow0 (c : Fin 8) : KWCPhys363.j 0 c = ![0, 0, 0, 0, 0, 0, 0, 0] c := by
  fin_cases c
  · exact j_entry0_0
  · exact j_entry0_1
  · exact j_entry0_2
  · exact j_entry0_3
  · exact j_entry0_4
  · exact j_entry0_5
  · exact j_entry0_6
  · exact j_entry0_7
theorem jrow1 (c : Fin 8) : KWCPhys363.j 1 c = ![0, 0, 0, 0, 0, 0, 0, 0] c := by
  fin_cases c
  · exact j_entry1_0
  · exact j_entry1_1
  · exact j_entry1_2
  · exact j_entry1_3
  · exact j_entry1_4
  · exact j_entry1_5
  · exact j_entry1_6
  · exact j_entry1_7
theorem jrow2 (c : Fin 8) : KWCPhys363.j 2 c = ![0, 0, 0, 0, 0, 0, 0, 1] c := by
  fin_cases c
  · exact j_entry2_0
  · exact j_entry2_1
  · exact j_entry2_2
  · exact j_entry2_3
  · exact j_entry2_4
  · exact j_entry2_5
  · exact j_entry2_6
  · exact j_entry2_7
theorem jrow3 (c : Fin 8) : KWCPhys363.j 3 c = ![0, 0, 0, 0, 0, 0, -1, 0] c := by
  fin_cases c
  · exact j_entry3_0
  · exact j_entry3_1
  · exact j_entry3_2
  · exact j_entry3_3
  · exact j_entry3_4
  · exact j_entry3_5
  · exact j_entry3_6
  · exact j_entry3_7
theorem jrow4 (c : Fin 8) : KWCPhys363.j 4 c = ![0, 0, 0, 0, 0, 0, 0, 0] c := by
  fin_cases c
  · exact j_entry4_0
  · exact j_entry4_1
  · exact j_entry4_2
  · exact j_entry4_3
  · exact j_entry4_4
  · exact j_entry4_5
  · exact j_entry4_6
  · exact j_entry4_7
theorem jrow5 (c : Fin 8) : KWCPhys363.j 5 c = ![0, 0, 0, 0, 0, 0, 0, 0] c := by
  fin_cases c
  · exact j_entry5_0
  · exact j_entry5_1
  · exact j_entry5_2
  · exact j_entry5_3
  · exact j_entry5_4
  · exact j_entry5_5
  · exact j_entry5_6
  · exact j_entry5_7
theorem jrow6 (c : Fin 8) : KWCPhys363.j 6 c = ![0, 0, 0, 1, 0, 0, 0, 0] c := by
  fin_cases c
  · exact j_entry6_0
  · exact j_entry6_1
  · exact j_entry6_2
  · exact j_entry6_3
  · exact j_entry6_4
  · exact j_entry6_5
  · exact j_entry6_6
  · exact j_entry6_7
theorem jrow7 (c : Fin 8) : KWCPhys363.j 7 c = ![0, 0, -1, 0, 0, 0, 0, 0] c := by
  fin_cases c
  · exact j_entry7_0
  · exact j_entry7_1
  · exact j_entry7_2
  · exact j_entry7_3
  · exact j_entry7_4
  · exact j_entry7_5
  · exact j_entry7_6
  · exact j_entry7_7
theorem j_table : KWCPhys363.j = ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0]] := by
  ext r c
  fin_cases r
  · exact jrow0 c
  · exact jrow1 c
  · exact jrow2 c
  · exact jrow3 c
  · exact jrow4 c
  · exact jrow5 c
  · exact jrow6 c
  · exact jrow7 c
theorem slot_anchor0 : slot (0 : Fin 24) = (0 : Fin 8) := rfl
theorem fibre_anchor0 : fibre (0 : Fin 24) = (0 : Fin 3) := rfl
theorem slot_anchor1 : slot (1 : Fin 24) = (0 : Fin 8) := rfl
theorem fibre_anchor1 : fibre (1 : Fin 24) = (1 : Fin 3) := rfl
theorem slot_anchor2 : slot (2 : Fin 24) = (0 : Fin 8) := rfl
theorem fibre_anchor2 : fibre (2 : Fin 24) = (2 : Fin 3) := rfl
theorem slot_anchor3 : slot (3 : Fin 24) = (1 : Fin 8) := rfl
theorem fibre_anchor3 : fibre (3 : Fin 24) = (0 : Fin 3) := rfl
theorem slot_anchor4 : slot (4 : Fin 24) = (1 : Fin 8) := rfl
theorem fibre_anchor4 : fibre (4 : Fin 24) = (1 : Fin 3) := rfl
theorem slot_anchor5 : slot (5 : Fin 24) = (1 : Fin 8) := rfl
theorem fibre_anchor5 : fibre (5 : Fin 24) = (2 : Fin 3) := rfl
theorem slot_anchor6 : slot (6 : Fin 24) = (2 : Fin 8) := rfl
theorem fibre_anchor6 : fibre (6 : Fin 24) = (0 : Fin 3) := rfl
theorem slot_anchor7 : slot (7 : Fin 24) = (2 : Fin 8) := rfl
theorem fibre_anchor7 : fibre (7 : Fin 24) = (1 : Fin 3) := rfl
theorem slot_anchor8 : slot (8 : Fin 24) = (2 : Fin 8) := rfl
theorem fibre_anchor8 : fibre (8 : Fin 24) = (2 : Fin 3) := rfl
theorem slot_anchor9 : slot (9 : Fin 24) = (3 : Fin 8) := rfl
theorem fibre_anchor9 : fibre (9 : Fin 24) = (0 : Fin 3) := rfl
theorem slot_anchor10 : slot (10 : Fin 24) = (3 : Fin 8) := rfl
theorem fibre_anchor10 : fibre (10 : Fin 24) = (1 : Fin 3) := rfl
theorem slot_anchor11 : slot (11 : Fin 24) = (3 : Fin 8) := rfl
theorem fibre_anchor11 : fibre (11 : Fin 24) = (2 : Fin 3) := rfl
theorem slot_anchor12 : slot (12 : Fin 24) = (4 : Fin 8) := rfl
theorem fibre_anchor12 : fibre (12 : Fin 24) = (0 : Fin 3) := rfl
theorem slot_anchor13 : slot (13 : Fin 24) = (4 : Fin 8) := rfl
theorem fibre_anchor13 : fibre (13 : Fin 24) = (1 : Fin 3) := rfl
theorem slot_anchor14 : slot (14 : Fin 24) = (4 : Fin 8) := rfl
theorem fibre_anchor14 : fibre (14 : Fin 24) = (2 : Fin 3) := rfl
theorem slot_anchor15 : slot (15 : Fin 24) = (5 : Fin 8) := rfl
theorem fibre_anchor15 : fibre (15 : Fin 24) = (0 : Fin 3) := rfl
theorem slot_anchor16 : slot (16 : Fin 24) = (5 : Fin 8) := rfl
theorem fibre_anchor16 : fibre (16 : Fin 24) = (1 : Fin 3) := rfl
theorem slot_anchor17 : slot (17 : Fin 24) = (5 : Fin 8) := rfl
theorem fibre_anchor17 : fibre (17 : Fin 24) = (2 : Fin 3) := rfl
theorem slot_anchor18 : slot (18 : Fin 24) = (6 : Fin 8) := rfl
theorem fibre_anchor18 : fibre (18 : Fin 24) = (0 : Fin 3) := rfl
theorem slot_anchor19 : slot (19 : Fin 24) = (6 : Fin 8) := rfl
theorem fibre_anchor19 : fibre (19 : Fin 24) = (1 : Fin 3) := rfl
theorem slot_anchor20 : slot (20 : Fin 24) = (6 : Fin 8) := rfl
theorem fibre_anchor20 : fibre (20 : Fin 24) = (2 : Fin 3) := rfl
theorem slot_anchor21 : slot (21 : Fin 24) = (7 : Fin 8) := rfl
theorem fibre_anchor21 : fibre (21 : Fin 24) = (0 : Fin 3) := rfl
theorem slot_anchor22 : slot (22 : Fin 24) = (7 : Fin 8) := rfl
theorem fibre_anchor22 : fibre (22 : Fin 24) = (1 : Fin 3) := rfl
theorem slot_anchor23 : slot (23 : Fin 24) = (7 : Fin 8) := rfl
theorem fibre_anchor23 : fibre (23 : Fin 24) = (2 : Fin 3) := rfl
theorem factor_Kmat0_Kmat0_2_0 : (Kmat0 * Kmat0) (2 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat0_2_1 : (Kmat0 * Kmat0) (2 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat0_2_2 : (Kmat0 * Kmat0) (2 : Fin 8) (2 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = -1
  norm_num
theorem factor_Kmat0_Kmat0_2_3 : (Kmat0 * Kmat0) (2 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat0_2_4 : (Kmat0 * Kmat0) (2 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat0_2_5 : (Kmat0 * Kmat0) (2 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat0_2_6 : (Kmat0 * Kmat0) (2 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat0_2_7 : (Kmat0 * Kmat0) (2 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat1_2_0 : (Kmat0 * Kmat1) (2 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat1_2_1 : (Kmat0 * Kmat1) (2 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat1_2_2 : (Kmat0 * Kmat1) (2 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * -1 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat1_2_3 : (Kmat0 * Kmat1) (2 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat1_2_4 : (Kmat0 * Kmat1) (2 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat1_2_5 : (Kmat0 * Kmat1) (2 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat1_2_6 : (Kmat0 * Kmat1) (2 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat1_2_7 : (Kmat0 * Kmat1) (2 : Fin 8) (7 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = -1
  norm_num
theorem factor_Kmat0_Kmat2_2_0 : (Kmat0 * Kmat2) (2 : Fin 8) (0 : Fin 8) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 1
  norm_num
theorem factor_Kmat0_Kmat2_2_1 : (Kmat0 * Kmat2) (2 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat2_2_2 : (Kmat0 * Kmat2) (2 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat2_2_3 : (Kmat0 * Kmat2) (2 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat2_2_4 : (Kmat0 * Kmat2) (2 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat2_2_5 : (Kmat0 * Kmat2) (2 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat2_2_6 : (Kmat0 * Kmat2) (2 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat2_2_7 : (Kmat0 * Kmat2) (2 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat0_2_0 : (Kmat1 * Kmat0) (2 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat0_2_1 : (Kmat1 * Kmat0) (2 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat0_2_2 : (Kmat1 * Kmat0) (2 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat0_2_3 : (Kmat1 * Kmat0) (2 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat0_2_4 : (Kmat1 * Kmat0) (2 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat0_2_5 : (Kmat1 * Kmat0) (2 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat0_2_6 : (Kmat1 * Kmat0) (2 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat0_2_7 : (Kmat1 * Kmat0) (2 : Fin 8) (7 : Fin 8) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 1
  norm_num
theorem factor_Kmat1_Kmat1_2_0 : (Kmat1 * Kmat1) (2 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat1_2_1 : (Kmat1 * Kmat1) (2 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat1_2_2 : (Kmat1 * Kmat1) (2 : Fin 8) (2 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = -1
  norm_num
theorem factor_Kmat1_Kmat1_2_3 : (Kmat1 * Kmat1) (2 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat1_2_4 : (Kmat1 * Kmat1) (2 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat1_2_5 : (Kmat1 * Kmat1) (2 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat1_2_6 : (Kmat1 * Kmat1) (2 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat1_2_7 : (Kmat1 * Kmat1) (2 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat2_2_0 : (Kmat1 * Kmat2) (2 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat2_2_1 : (Kmat1 * Kmat2) (2 : Fin 8) (1 : Fin 8) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 1
  norm_num
theorem factor_Kmat1_Kmat2_2_2 : (Kmat1 * Kmat2) (2 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat2_2_3 : (Kmat1 * Kmat2) (2 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat2_2_4 : (Kmat1 * Kmat2) (2 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat2_2_5 : (Kmat1 * Kmat2) (2 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat2_2_6 : (Kmat1 * Kmat2) (2 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat2_2_7 : (Kmat1 * Kmat2) (2 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat0_2_0 : (Kmat2 * Kmat0) (2 : Fin 8) (0 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * -1 + 0)))))))) = -1
  norm_num
theorem factor_Kmat2_Kmat0_2_1 : (Kmat2 * Kmat0) (2 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat0_2_2 : (Kmat2 * Kmat0) (2 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat0_2_3 : (Kmat2 * Kmat0) (2 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat0_2_4 : (Kmat2 * Kmat0) (2 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat0_2_5 : (Kmat2 * Kmat0) (2 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat0_2_6 : (Kmat2 * Kmat0) (2 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat0_2_7 : (Kmat2 * Kmat0) (2 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat1_2_0 : (Kmat2 * Kmat1) (2 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat1_2_1 : (Kmat2 * Kmat1) (2 : Fin 8) (1 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * -1 + 0)))))))) = -1
  norm_num
theorem factor_Kmat2_Kmat1_2_2 : (Kmat2 * Kmat1) (2 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat1_2_3 : (Kmat2 * Kmat1) (2 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat1_2_4 : (Kmat2 * Kmat1) (2 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat1_2_5 : (Kmat2 * Kmat1) (2 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat1_2_6 : (Kmat2 * Kmat1) (2 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat1_2_7 : (Kmat2 * Kmat1) (2 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat2_2_0 : (Kmat2 * Kmat2) (2 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat2_2_1 : (Kmat2 * Kmat2) (2 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat2_2_2 : (Kmat2 * Kmat2) (2 : Fin 8) (2 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * -1 + 0)))))))) = -1
  norm_num
theorem factor_Kmat2_Kmat2_2_3 : (Kmat2 * Kmat2) (2 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat2_2_4 : (Kmat2 * Kmat2) (2 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat2_2_5 : (Kmat2 * Kmat2) (2 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat2_2_6 : (Kmat2 * Kmat2) (2 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat2_2_7 : (Kmat2 * Kmat2) (2 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat0_2_0 : (Nx * Kmat0) (2 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat0_2_1 : (Nx * Kmat0) (2 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat0_2_2 : (Nx * Kmat0) (2 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat0_2_3 : (Nx * Kmat0) (2 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat0_2_4 : (Nx * Kmat0) (2 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat0_2_5 : (Nx * Kmat0) (2 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat0_2_6 : (Nx * Kmat0) (2 : Fin 8) (6 : Fin 8) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 1
  norm_num
theorem factor_Nx_Kmat0_2_7 : (Nx * Kmat0) (2 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat1_2_0 : (Nx * Kmat1) (2 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat1_2_1 : (Nx * Kmat1) (2 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat1_2_2 : (Nx * Kmat1) (2 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat1_2_3 : (Nx * Kmat1) (2 : Fin 8) (3 : Fin 8) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 1
  norm_num
theorem factor_Nx_Kmat1_2_4 : (Nx * Kmat1) (2 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat1_2_5 : (Nx * Kmat1) (2 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat1_2_6 : (Nx * Kmat1) (2 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat1_2_7 : (Nx * Kmat1) (2 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat2_2_0 : (Nx * Kmat2) (2 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat2_2_1 : (Nx * Kmat2) (2 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat2_2_2 : (Nx * Kmat2) (2 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat2_2_3 : (Nx * Kmat2) (2 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat2_2_4 : (Nx * Kmat2) (2 : Fin 8) (4 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * 1 + (0 * 0 + (0 * 0 + 0)))))))) = -1
  norm_num
theorem factor_Nx_Kmat2_2_5 : (Nx * Kmat2) (2 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat2_2_6 : (Nx * Kmat2) (2 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat2_2_7 : (Nx * Kmat2) (2 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat0_2_0 : (Nw * Kmat0) (2 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat0_2_1 : (Nw * Kmat0) (2 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat0_2_2 : (Nw * Kmat0) (2 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat0_2_3 : (Nw * Kmat0) (2 : Fin 8) (3 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = -1
  norm_num
theorem factor_Nw_Kmat0_2_4 : (Nw * Kmat0) (2 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat0_2_5 : (Nw * Kmat0) (2 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat0_2_6 : (Nw * Kmat0) (2 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat0_2_7 : (Nw * Kmat0) (2 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat1_2_0 : (Nw * Kmat1) (2 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat1_2_1 : (Nw * Kmat1) (2 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat1_2_2 : (Nw * Kmat1) (2 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat1_2_3 : (Nw * Kmat1) (2 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat1_2_4 : (Nw * Kmat1) (2 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat1_2_5 : (Nw * Kmat1) (2 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat1_2_6 : (Nw * Kmat1) (2 : Fin 8) (6 : Fin 8) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 1
  norm_num
theorem factor_Nw_Kmat1_2_7 : (Nw * Kmat1) (2 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat2_2_0 : (Nw * Kmat2) (2 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat2_2_1 : (Nw * Kmat2) (2 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat2_2_2 : (Nw * Kmat2) (2 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat2_2_3 : (Nw * Kmat2) (2 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat2_2_4 : (Nw * Kmat2) (2 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat2_2_5 : (Nw * Kmat2) (2 : Fin 8) (5 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = -1
  norm_num
theorem factor_Nw_Kmat2_2_6 : (Nw * Kmat2) (2 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat2_2_7 : (Nw * Kmat2) (2 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Nw_2_0 : (Nx * Nw) (2 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Nw_2_1 : (Nx * Nw) (2 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Nw_2_2 : (Nx * Nw) (2 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Nw_2_3 : (Nx * Nw) (2 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Nw_2_4 : (Nx * Nw) (2 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Nw_2_5 : (Nx * Nw) (2 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 1 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Nw_2_6 : (Nx * Nw) (2 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Nw_2_7 : (Nx * Nw) (2 : Fin 8) (7 : Fin 8) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (-1 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 1
  norm_num
theorem factor_adT_adT_0_0 : (adT * adT) (0 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adT_adT_0_1 : (adT * adT) (0 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 1 + 0))) = 0
  norm_num
theorem factor_adT_adT_0_2 : (adT * adT) (0 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * -1 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adT_adT_1_0 : (adT * adT) (1 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + 0))) = 0
  norm_num
theorem factor_adT_adT_1_1 : (adT * adT) (1 : Fin 3) (1 : Fin 3) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 1 + 0))) = -1
  norm_num
theorem factor_adT_adT_1_2 : (adT * adT) (1 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * -1 + (-1 * 0 + 0))) = 0
  norm_num
theorem factor_adT_adXf_0_0 : (adT * adXf) (0 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * -1 + 0))) = 0
  norm_num
theorem factor_adT_adXf_0_1 : (adT * adXf) (0 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adT_adXf_0_2 : (adT * adXf) (0 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adT_adXf_1_0 : (adT * adXf) (1 : Fin 3) (0 : Fin 3) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * -1 + 0))) = 1
  norm_num
theorem factor_adT_adXf_1_1 : (adT * adXf) (1 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + 0))) = 0
  norm_num
theorem factor_adT_adXf_1_2 : (adT * adXf) (1 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (0 * 0 + (-1 * 0 + 0))) = 0
  norm_num
theorem factor_adT_adYf_0_0 : (adT * adYf) (0 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 1 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adT_adYf_0_1 : (adT * adYf) (0 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * -1 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adT_adYf_0_2 : (adT * adYf) (0 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adT_adYf_1_0 : (adT * adYf) (1 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 1 + (-1 * 0 + 0))) = 0
  norm_num
theorem factor_adT_adYf_1_1 : (adT * adYf) (1 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * -1 + (0 * 0 + (-1 * 0 + 0))) = 0
  norm_num
theorem factor_adT_adYf_1_2 : (adT * adYf) (1 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + 0))) = 0
  norm_num
theorem factor_adXf_adT_0_0 : (adXf * adT) (0 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (1 * 0 + 0))) = 0
  norm_num
theorem factor_adXf_adT_0_1 : (adXf * adT) (0 : Fin 3) (1 : Fin 3) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (1 * 1 + 0))) = 1
  norm_num
theorem factor_adXf_adT_0_2 : (adXf * adT) (0 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * -1 + (1 * 0 + 0))) = 0
  norm_num
theorem factor_adXf_adT_1_0 : (adXf * adT) (1 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adXf_adT_1_1 : (adXf * adT) (1 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 1 + 0))) = 0
  norm_num
theorem factor_adXf_adT_1_2 : (adXf * adT) (1 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * -1 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adXf_adXf_0_0 : (adXf * adXf) (0 : Fin 3) (0 : Fin 3) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (1 * -1 + 0))) = -1
  norm_num
theorem factor_adXf_adXf_0_1 : (adXf * adXf) (0 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (1 * 0 + 0))) = 0
  norm_num
theorem factor_adXf_adXf_0_2 : (adXf * adXf) (0 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (0 * 0 + (1 * 0 + 0))) = 0
  norm_num
theorem factor_adXf_adXf_1_0 : (adXf * adXf) (1 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * -1 + 0))) = 0
  norm_num
theorem factor_adXf_adXf_1_1 : (adXf * adXf) (1 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adXf_adXf_1_2 : (adXf * adXf) (1 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adXf_adYf_0_0 : (adXf * adYf) (0 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 1 + (1 * 0 + 0))) = 0
  norm_num
theorem factor_adXf_adYf_0_1 : (adXf * adYf) (0 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * -1 + (0 * 0 + (1 * 0 + 0))) = 0
  norm_num
theorem factor_adXf_adYf_0_2 : (adXf * adYf) (0 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (1 * 0 + 0))) = 0
  norm_num
theorem factor_adXf_adYf_1_0 : (adXf * adYf) (1 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 1 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adXf_adYf_1_1 : (adXf * adYf) (1 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * -1 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adXf_adYf_1_2 : (adXf * adYf) (1 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adYf_adT_0_0 : (adYf * adT) (0 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adYf_adT_0_1 : (adYf * adT) (0 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 1 + 0))) = 0
  norm_num
theorem factor_adYf_adT_0_2 : (adYf * adT) (0 : Fin 3) (2 : Fin 3) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * -1 + (0 * 0 + 0))) = 1
  norm_num
theorem factor_adYf_adT_1_0 : (adYf * adT) (1 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adYf_adT_1_1 : (adYf * adT) (1 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 1 + 0))) = 0
  norm_num
theorem factor_adYf_adT_1_2 : (adYf * adT) (1 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * -1 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adYf_adXf_0_0 : (adYf * adXf) (0 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * -1 + 0))) = 0
  norm_num
theorem factor_adYf_adXf_0_1 : (adYf * adXf) (0 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adYf_adXf_0_2 : (adYf * adXf) (0 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (-1 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adYf_adXf_1_0 : (adYf * adXf) (1 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * -1 + 0))) = 0
  norm_num
theorem factor_adYf_adXf_1_1 : (adYf * adXf) (1 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adYf_adXf_1_2 : (adYf * adXf) (1 : Fin 3) (2 : Fin 3) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 1 + (0 * 0 + (0 * 0 + 0))) = 1
  norm_num
theorem factor_adYf_adYf_0_0 : (adYf * adYf) (0 : Fin 3) (0 : Fin 3) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 1 + (0 * 0 + 0))) = -1
  norm_num
theorem factor_adYf_adYf_0_1 : (adYf * adYf) (0 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * -1 + (-1 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adYf_adYf_0_2 : (adYf * adYf) (0 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adYf_adYf_1_0 : (adYf * adYf) (1 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 1 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adYf_adYf_1_1 : (adYf * adYf) (1 : Fin 3) (1 : Fin 3) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * -1 + (0 * 0 + (0 * 0 + 0))) = -1
  norm_num
theorem factor_adYf_adYf_1_2 : (adYf * adYf) (1 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 * 0 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num

theorem G_entry6_0 : G (6 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor6, fibre_anchor0, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_1 : G (6 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor6, fibre_anchor1, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_2 : G (6 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor6, fibre_anchor2, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_3 : G (6 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor6, fibre_anchor3, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_4 : G (6 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor6, fibre_anchor4, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_5 : G (6 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor6, fibre_anchor5, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_6 : G (6 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_7 : G (6 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_8 : G (6 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor8, fibre_anchor6, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_9 : G (6 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor9, fibre_anchor6, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_10 : G (6 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor10, fibre_anchor6, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_11 : G (6 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor11, fibre_anchor6, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_12 : G (6 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor12, fibre_anchor6, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_13 : G (6 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor13, fibre_anchor6, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_14 : G (6 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor14, fibre_anchor6, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_15 : G (6 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor15, fibre_anchor6, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_16 : G (6 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor16, fibre_anchor6, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_17 : G (6 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor17, fibre_anchor6, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_18 : G (6 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor18, fibre_anchor6, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_19 : G (6 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor19, fibre_anchor6, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_20 : G (6 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor20, fibre_anchor6, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_21 : G (6 : Fin 24) (21 : Fin 24) = 1 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor21, fibre_anchor6, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_22 : G (6 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry6_23 : G (6 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_row6 (c : Fin 24) : G 6 c = if c = 21 then 1 else 0 := by
  fin_cases c
  · change G 6 (0 : Fin 24) = 0
    exact G_entry6_0
  · change G 6 (1 : Fin 24) = 0
    exact G_entry6_1
  · change G 6 (2 : Fin 24) = 0
    exact G_entry6_2
  · change G 6 (3 : Fin 24) = 0
    exact G_entry6_3
  · change G 6 (4 : Fin 24) = 0
    exact G_entry6_4
  · change G 6 (5 : Fin 24) = 0
    exact G_entry6_5
  · change G 6 (6 : Fin 24) = 0
    exact G_entry6_6
  · change G 6 (7 : Fin 24) = 0
    exact G_entry6_7
  · change G 6 (8 : Fin 24) = 0
    exact G_entry6_8
  · change G 6 (9 : Fin 24) = 0
    exact G_entry6_9
  · change G 6 (10 : Fin 24) = 0
    exact G_entry6_10
  · change G 6 (11 : Fin 24) = 0
    exact G_entry6_11
  · change G 6 (12 : Fin 24) = 0
    exact G_entry6_12
  · change G 6 (13 : Fin 24) = 0
    exact G_entry6_13
  · change G 6 (14 : Fin 24) = 0
    exact G_entry6_14
  · change G 6 (15 : Fin 24) = 0
    exact G_entry6_15
  · change G 6 (16 : Fin 24) = 0
    exact G_entry6_16
  · change G 6 (17 : Fin 24) = 0
    exact G_entry6_17
  · change G 6 (18 : Fin 24) = 0
    exact G_entry6_18
  · change G 6 (19 : Fin 24) = 0
    exact G_entry6_19
  · change G 6 (20 : Fin 24) = 0
    exact G_entry6_20
  · change G 6 (21 : Fin 24) = 1
    exact G_entry6_21
  · change G 6 (22 : Fin 24) = 0
    exact G_entry6_22
  · change G 6 (23 : Fin 24) = 0
    exact G_entry6_23
theorem G_entry7_0 : G (7 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor7, fibre_anchor0, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_1 : G (7 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor7, fibre_anchor1, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_2 : G (7 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor7, fibre_anchor2, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_3 : G (7 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor7, fibre_anchor3, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_4 : G (7 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor7, fibre_anchor4, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_5 : G (7 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor7, fibre_anchor5, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_6 : G (7 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_7 : G (7 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_8 : G (7 : Fin 24) (8 : Fin 24) = -1 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor8, fibre_anchor7, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_9 : G (7 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor9, fibre_anchor7, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_10 : G (7 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor10, fibre_anchor7, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_11 : G (7 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor11, fibre_anchor7, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_12 : G (7 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor12, fibre_anchor7, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_13 : G (7 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor13, fibre_anchor7, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_14 : G (7 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor14, fibre_anchor7, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_15 : G (7 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor15, fibre_anchor7, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_16 : G (7 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor16, fibre_anchor7, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_17 : G (7 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor17, fibre_anchor7, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_18 : G (7 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor18, fibre_anchor7, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_19 : G (7 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor19, fibre_anchor7, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_20 : G (7 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor20, fibre_anchor7, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_21 : G (7 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor21, fibre_anchor7, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_22 : G (7 : Fin 24) (22 : Fin 24) = 1 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry7_23 : G (7 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_row7 (c : Fin 24) : G 7 c = if c = 8 then -1 else if c = 22 then 1 else 0 := by
  fin_cases c
  · change G 7 (0 : Fin 24) = 0
    exact G_entry7_0
  · change G 7 (1 : Fin 24) = 0
    exact G_entry7_1
  · change G 7 (2 : Fin 24) = 0
    exact G_entry7_2
  · change G 7 (3 : Fin 24) = 0
    exact G_entry7_3
  · change G 7 (4 : Fin 24) = 0
    exact G_entry7_4
  · change G 7 (5 : Fin 24) = 0
    exact G_entry7_5
  · change G 7 (6 : Fin 24) = 0
    exact G_entry7_6
  · change G 7 (7 : Fin 24) = 0
    exact G_entry7_7
  · change G 7 (8 : Fin 24) = -1
    exact G_entry7_8
  · change G 7 (9 : Fin 24) = 0
    exact G_entry7_9
  · change G 7 (10 : Fin 24) = 0
    exact G_entry7_10
  · change G 7 (11 : Fin 24) = 0
    exact G_entry7_11
  · change G 7 (12 : Fin 24) = 0
    exact G_entry7_12
  · change G 7 (13 : Fin 24) = 0
    exact G_entry7_13
  · change G 7 (14 : Fin 24) = 0
    exact G_entry7_14
  · change G 7 (15 : Fin 24) = 0
    exact G_entry7_15
  · change G 7 (16 : Fin 24) = 0
    exact G_entry7_16
  · change G 7 (17 : Fin 24) = 0
    exact G_entry7_17
  · change G 7 (18 : Fin 24) = 0
    exact G_entry7_18
  · change G 7 (19 : Fin 24) = 0
    exact G_entry7_19
  · change G 7 (20 : Fin 24) = 0
    exact G_entry7_20
  · change G 7 (21 : Fin 24) = 0
    exact G_entry7_21
  · change G 7 (22 : Fin 24) = 1
    exact G_entry7_22
  · change G 7 (23 : Fin 24) = 0
    exact G_entry7_23
theorem L_entry6_0 : L (6 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor6, fibre_anchor0, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_1 : L (6 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor6, fibre_anchor1, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_2 : L (6 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor6, fibre_anchor2, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_3 : L (6 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor6, fibre_anchor3, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_4 : L (6 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor6, fibre_anchor4, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_5 : L (6 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor6, fibre_anchor5, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_6 : L (6 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_7 : L (6 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_8 : L (6 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor8, fibre_anchor6, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_9 : L (6 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor9, fibre_anchor6, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_10 : L (6 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor10, fibre_anchor6, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_11 : L (6 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor11, fibre_anchor6, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_12 : L (6 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor12, fibre_anchor6, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_13 : L (6 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor13, fibre_anchor6, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_14 : L (6 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor14, fibre_anchor6, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_15 : L (6 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor15, fibre_anchor6, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_16 : L (6 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor16, fibre_anchor6, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_17 : L (6 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor17, fibre_anchor6, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_18 : L (6 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor18, fibre_anchor6, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_19 : L (6 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor19, fibre_anchor6, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_20 : L (6 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor20, fibre_anchor6, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_21 : L (6 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor21, fibre_anchor6, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_22 : L (6 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry6_23 : L (6 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_row6 (c : Fin 24) : L 6 c = 0 := by
  fin_cases c
  · change L 6 (0 : Fin 24) = 0
    exact L_entry6_0
  · change L 6 (1 : Fin 24) = 0
    exact L_entry6_1
  · change L 6 (2 : Fin 24) = 0
    exact L_entry6_2
  · change L 6 (3 : Fin 24) = 0
    exact L_entry6_3
  · change L 6 (4 : Fin 24) = 0
    exact L_entry6_4
  · change L 6 (5 : Fin 24) = 0
    exact L_entry6_5
  · change L 6 (6 : Fin 24) = 0
    exact L_entry6_6
  · change L 6 (7 : Fin 24) = 0
    exact L_entry6_7
  · change L 6 (8 : Fin 24) = 0
    exact L_entry6_8
  · change L 6 (9 : Fin 24) = 0
    exact L_entry6_9
  · change L 6 (10 : Fin 24) = 0
    exact L_entry6_10
  · change L 6 (11 : Fin 24) = 0
    exact L_entry6_11
  · change L 6 (12 : Fin 24) = 0
    exact L_entry6_12
  · change L 6 (13 : Fin 24) = 0
    exact L_entry6_13
  · change L 6 (14 : Fin 24) = 0
    exact L_entry6_14
  · change L 6 (15 : Fin 24) = 0
    exact L_entry6_15
  · change L 6 (16 : Fin 24) = 0
    exact L_entry6_16
  · change L 6 (17 : Fin 24) = 0
    exact L_entry6_17
  · change L 6 (18 : Fin 24) = 0
    exact L_entry6_18
  · change L 6 (19 : Fin 24) = 0
    exact L_entry6_19
  · change L 6 (20 : Fin 24) = 0
    exact L_entry6_20
  · change L 6 (21 : Fin 24) = 0
    exact L_entry6_21
  · change L 6 (22 : Fin 24) = 0
    exact L_entry6_22
  · change L 6 (23 : Fin 24) = 0
    exact L_entry6_23
theorem L_entry7_0 : L (7 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor7, fibre_anchor0, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_1 : L (7 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor7, fibre_anchor1, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_2 : L (7 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor7, fibre_anchor2, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_3 : L (7 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor7, fibre_anchor3, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_4 : L (7 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor7, fibre_anchor4, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_5 : L (7 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor7, fibre_anchor5, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_6 : L (7 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_7 : L (7 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_8 : L (7 : Fin 24) (8 : Fin 24) = -1 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor8, fibre_anchor7, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_9 : L (7 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor9, fibre_anchor7, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_10 : L (7 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor10, fibre_anchor7, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_11 : L (7 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor11, fibre_anchor7, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_12 : L (7 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor12, fibre_anchor7, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_13 : L (7 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor13, fibre_anchor7, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_14 : L (7 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor14, fibre_anchor7, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_15 : L (7 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor15, fibre_anchor7, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_16 : L (7 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor16, fibre_anchor7, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_17 : L (7 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor17, fibre_anchor7, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_18 : L (7 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor18, fibre_anchor7, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_19 : L (7 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor19, fibre_anchor7, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_20 : L (7 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor20, fibre_anchor7, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_21 : L (7 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor21, fibre_anchor7, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_22 : L (7 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry7_23 : L (7 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_row7 (c : Fin 24) : L 7 c = if c = 8 then -1 else 0 := by
  fin_cases c
  · change L 7 (0 : Fin 24) = 0
    exact L_entry7_0
  · change L 7 (1 : Fin 24) = 0
    exact L_entry7_1
  · change L 7 (2 : Fin 24) = 0
    exact L_entry7_2
  · change L 7 (3 : Fin 24) = 0
    exact L_entry7_3
  · change L 7 (4 : Fin 24) = 0
    exact L_entry7_4
  · change L 7 (5 : Fin 24) = 0
    exact L_entry7_5
  · change L 7 (6 : Fin 24) = 0
    exact L_entry7_6
  · change L 7 (7 : Fin 24) = 0
    exact L_entry7_7
  · change L 7 (8 : Fin 24) = -1
    exact L_entry7_8
  · change L 7 (9 : Fin 24) = 0
    exact L_entry7_9
  · change L 7 (10 : Fin 24) = 0
    exact L_entry7_10
  · change L 7 (11 : Fin 24) = 0
    exact L_entry7_11
  · change L 7 (12 : Fin 24) = 0
    exact L_entry7_12
  · change L 7 (13 : Fin 24) = 0
    exact L_entry7_13
  · change L 7 (14 : Fin 24) = 0
    exact L_entry7_14
  · change L 7 (15 : Fin 24) = 0
    exact L_entry7_15
  · change L 7 (16 : Fin 24) = 0
    exact L_entry7_16
  · change L 7 (17 : Fin 24) = 0
    exact L_entry7_17
  · change L 7 (18 : Fin 24) = 0
    exact L_entry7_18
  · change L 7 (19 : Fin 24) = 0
    exact L_entry7_19
  · change L 7 (20 : Fin 24) = 0
    exact L_entry7_20
  · change L 7 (21 : Fin 24) = 0
    exact L_entry7_21
  · change L 7 (22 : Fin 24) = 0
    exact L_entry7_22
  · change L 7 (23 : Fin 24) = 0
    exact L_entry7_23
theorem GG_entry6_0 : GG (6 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor6, fibre_anchor0, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_1 : GG (6 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor6, fibre_anchor1, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_2 : GG (6 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor6, fibre_anchor2, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_3 : GG (6 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor6, fibre_anchor3, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_4 : GG (6 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor6, fibre_anchor4, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_5 : GG (6 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor6, fibre_anchor5, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_6 : GG (6 : Fin 24) (6 : Fin 24) = -1 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_7 : GG (6 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_8 : GG (6 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor8, fibre_anchor6, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_9 : GG (6 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor9, fibre_anchor6, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_10 : GG (6 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor10, fibre_anchor6, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_11 : GG (6 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor11, fibre_anchor6, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_12 : GG (6 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor12, fibre_anchor6, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_13 : GG (6 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor13, fibre_anchor6, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_14 : GG (6 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor14, fibre_anchor6, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_15 : GG (6 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor15, fibre_anchor6, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_16 : GG (6 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor16, fibre_anchor6, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_17 : GG (6 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor17, fibre_anchor6, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_18 : GG (6 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor18, fibre_anchor6, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_19 : GG (6 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor19, fibre_anchor6, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_20 : GG (6 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor20, fibre_anchor6, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_21 : GG (6 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor21, fibre_anchor6, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_22 : GG (6 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry6_23 : GG (6 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_row6 (c : Fin 24) : GG 6 c = if c = 6 then -1 else 0 := by
  fin_cases c
  · change GG 6 (0 : Fin 24) = 0
    exact GG_entry6_0
  · change GG 6 (1 : Fin 24) = 0
    exact GG_entry6_1
  · change GG 6 (2 : Fin 24) = 0
    exact GG_entry6_2
  · change GG 6 (3 : Fin 24) = 0
    exact GG_entry6_3
  · change GG 6 (4 : Fin 24) = 0
    exact GG_entry6_4
  · change GG 6 (5 : Fin 24) = 0
    exact GG_entry6_5
  · change GG 6 (6 : Fin 24) = -1
    exact GG_entry6_6
  · change GG 6 (7 : Fin 24) = 0
    exact GG_entry6_7
  · change GG 6 (8 : Fin 24) = 0
    exact GG_entry6_8
  · change GG 6 (9 : Fin 24) = 0
    exact GG_entry6_9
  · change GG 6 (10 : Fin 24) = 0
    exact GG_entry6_10
  · change GG 6 (11 : Fin 24) = 0
    exact GG_entry6_11
  · change GG 6 (12 : Fin 24) = 0
    exact GG_entry6_12
  · change GG 6 (13 : Fin 24) = 0
    exact GG_entry6_13
  · change GG 6 (14 : Fin 24) = 0
    exact GG_entry6_14
  · change GG 6 (15 : Fin 24) = 0
    exact GG_entry6_15
  · change GG 6 (16 : Fin 24) = 0
    exact GG_entry6_16
  · change GG 6 (17 : Fin 24) = 0
    exact GG_entry6_17
  · change GG 6 (18 : Fin 24) = 0
    exact GG_entry6_18
  · change GG 6 (19 : Fin 24) = 0
    exact GG_entry6_19
  · change GG 6 (20 : Fin 24) = 0
    exact GG_entry6_20
  · change GG 6 (21 : Fin 24) = 0
    exact GG_entry6_21
  · change GG 6 (22 : Fin 24) = 0
    exact GG_entry6_22
  · change GG 6 (23 : Fin 24) = 0
    exact GG_entry6_23
theorem GG_entry7_0 : GG (7 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor7, fibre_anchor0, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_1 : GG (7 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor7, fibre_anchor1, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_2 : GG (7 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor7, fibre_anchor2, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_3 : GG (7 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor7, fibre_anchor3, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_4 : GG (7 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor7, fibre_anchor4, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_5 : GG (7 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor7, fibre_anchor5, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_6 : GG (7 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_7 : GG (7 : Fin 24) (7 : Fin 24) = -2 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_8 : GG (7 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor8, fibre_anchor7, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_9 : GG (7 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor9, fibre_anchor7, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_10 : GG (7 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor10, fibre_anchor7, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_11 : GG (7 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor11, fibre_anchor7, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_12 : GG (7 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor12, fibre_anchor7, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_13 : GG (7 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor13, fibre_anchor7, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_14 : GG (7 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor14, fibre_anchor7, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_15 : GG (7 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor15, fibre_anchor7, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_16 : GG (7 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor16, fibre_anchor7, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_17 : GG (7 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor17, fibre_anchor7, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_18 : GG (7 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor18, fibre_anchor7, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_19 : GG (7 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor19, fibre_anchor7, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_20 : GG (7 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor20, fibre_anchor7, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_21 : GG (7 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor21, fibre_anchor7, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_22 : GG (7 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_entry7_23 : GG (7 : Fin 24) (23 : Fin 24) = -2 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_eight]
  all_goals norm_num
theorem GG_row7 (c : Fin 24) : GG 7 c = if c = 7 then -2 else if c = 23 then -2 else 0 := by
  fin_cases c
  · change GG 7 (0 : Fin 24) = 0
    exact GG_entry7_0
  · change GG 7 (1 : Fin 24) = 0
    exact GG_entry7_1
  · change GG 7 (2 : Fin 24) = 0
    exact GG_entry7_2
  · change GG 7 (3 : Fin 24) = 0
    exact GG_entry7_3
  · change GG 7 (4 : Fin 24) = 0
    exact GG_entry7_4
  · change GG 7 (5 : Fin 24) = 0
    exact GG_entry7_5
  · change GG 7 (6 : Fin 24) = 0
    exact GG_entry7_6
  · change GG 7 (7 : Fin 24) = -2
    exact GG_entry7_7
  · change GG 7 (8 : Fin 24) = 0
    exact GG_entry7_8
  · change GG 7 (9 : Fin 24) = 0
    exact GG_entry7_9
  · change GG 7 (10 : Fin 24) = 0
    exact GG_entry7_10
  · change GG 7 (11 : Fin 24) = 0
    exact GG_entry7_11
  · change GG 7 (12 : Fin 24) = 0
    exact GG_entry7_12
  · change GG 7 (13 : Fin 24) = 0
    exact GG_entry7_13
  · change GG 7 (14 : Fin 24) = 0
    exact GG_entry7_14
  · change GG 7 (15 : Fin 24) = 0
    exact GG_entry7_15
  · change GG 7 (16 : Fin 24) = 0
    exact GG_entry7_16
  · change GG 7 (17 : Fin 24) = 0
    exact GG_entry7_17
  · change GG 7 (18 : Fin 24) = 0
    exact GG_entry7_18
  · change GG 7 (19 : Fin 24) = 0
    exact GG_entry7_19
  · change GG 7 (20 : Fin 24) = 0
    exact GG_entry7_20
  · change GG 7 (21 : Fin 24) = 0
    exact GG_entry7_21
  · change GG 7 (22 : Fin 24) = 0
    exact GG_entry7_22
  · change GG 7 (23 : Fin 24) = -2
    exact GG_entry7_23
theorem GL_entry6_0 : GL (6 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor6, fibre_anchor0, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_1 : GL (6 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor6, fibre_anchor1, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_2 : GL (6 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor6, fibre_anchor2, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_3 : GL (6 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor6, fibre_anchor3, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_4 : GL (6 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor6, fibre_anchor4, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_5 : GL (6 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor6, fibre_anchor5, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_6 : GL (6 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_7 : GL (6 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_8 : GL (6 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor8, fibre_anchor6, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_9 : GL (6 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor9, fibre_anchor6, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_10 : GL (6 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor10, fibre_anchor6, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_11 : GL (6 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor11, fibre_anchor6, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_12 : GL (6 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor12, fibre_anchor6, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_13 : GL (6 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor13, fibre_anchor6, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_14 : GL (6 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor14, fibre_anchor6, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_15 : GL (6 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor15, fibre_anchor6, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_16 : GL (6 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor16, fibre_anchor6, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_17 : GL (6 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor17, fibre_anchor6, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_18 : GL (6 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor18, fibre_anchor6, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_19 : GL (6 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor19, fibre_anchor6, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_20 : GL (6 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor20, fibre_anchor6, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_21 : GL (6 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor21, fibre_anchor6, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_22 : GL (6 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry6_23 : GL (6 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_row6 (c : Fin 24) : GL 6 c = 0 := by
  fin_cases c
  · change GL 6 (0 : Fin 24) = 0
    exact GL_entry6_0
  · change GL 6 (1 : Fin 24) = 0
    exact GL_entry6_1
  · change GL 6 (2 : Fin 24) = 0
    exact GL_entry6_2
  · change GL 6 (3 : Fin 24) = 0
    exact GL_entry6_3
  · change GL 6 (4 : Fin 24) = 0
    exact GL_entry6_4
  · change GL 6 (5 : Fin 24) = 0
    exact GL_entry6_5
  · change GL 6 (6 : Fin 24) = 0
    exact GL_entry6_6
  · change GL 6 (7 : Fin 24) = 0
    exact GL_entry6_7
  · change GL 6 (8 : Fin 24) = 0
    exact GL_entry6_8
  · change GL 6 (9 : Fin 24) = 0
    exact GL_entry6_9
  · change GL 6 (10 : Fin 24) = 0
    exact GL_entry6_10
  · change GL 6 (11 : Fin 24) = 0
    exact GL_entry6_11
  · change GL 6 (12 : Fin 24) = 0
    exact GL_entry6_12
  · change GL 6 (13 : Fin 24) = 0
    exact GL_entry6_13
  · change GL 6 (14 : Fin 24) = 0
    exact GL_entry6_14
  · change GL 6 (15 : Fin 24) = 0
    exact GL_entry6_15
  · change GL 6 (16 : Fin 24) = 0
    exact GL_entry6_16
  · change GL 6 (17 : Fin 24) = 0
    exact GL_entry6_17
  · change GL 6 (18 : Fin 24) = 0
    exact GL_entry6_18
  · change GL 6 (19 : Fin 24) = 0
    exact GL_entry6_19
  · change GL 6 (20 : Fin 24) = 0
    exact GL_entry6_20
  · change GL 6 (21 : Fin 24) = 0
    exact GL_entry6_21
  · change GL 6 (22 : Fin 24) = 0
    exact GL_entry6_22
  · change GL 6 (23 : Fin 24) = 0
    exact GL_entry6_23
theorem GL_entry7_0 : GL (7 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor7, fibre_anchor0, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_1 : GL (7 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor7, fibre_anchor1, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_2 : GL (7 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor7, fibre_anchor2, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_3 : GL (7 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor7, fibre_anchor3, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_4 : GL (7 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor7, fibre_anchor4, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_5 : GL (7 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor7, fibre_anchor5, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_6 : GL (7 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_7 : GL (7 : Fin 24) (7 : Fin 24) = -1 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_8 : GL (7 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor8, fibre_anchor7, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_9 : GL (7 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor9, fibre_anchor7, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_10 : GL (7 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor10, fibre_anchor7, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_11 : GL (7 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor11, fibre_anchor7, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_12 : GL (7 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor12, fibre_anchor7, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_13 : GL (7 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor13, fibre_anchor7, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_14 : GL (7 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor14, fibre_anchor7, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_15 : GL (7 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor15, fibre_anchor7, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_16 : GL (7 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor16, fibre_anchor7, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_17 : GL (7 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor17, fibre_anchor7, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_18 : GL (7 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor18, fibre_anchor7, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_19 : GL (7 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor19, fibre_anchor7, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_20 : GL (7 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor20, fibre_anchor7, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_21 : GL (7 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor21, fibre_anchor7, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_22 : GL (7 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry7_23 : GL (7 : Fin 24) (23 : Fin 24) = -1 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_row7 (c : Fin 24) : GL 7 c = if c = 7 then -1 else if c = 23 then -1 else 0 := by
  fin_cases c
  · change GL 7 (0 : Fin 24) = 0
    exact GL_entry7_0
  · change GL 7 (1 : Fin 24) = 0
    exact GL_entry7_1
  · change GL 7 (2 : Fin 24) = 0
    exact GL_entry7_2
  · change GL 7 (3 : Fin 24) = 0
    exact GL_entry7_3
  · change GL 7 (4 : Fin 24) = 0
    exact GL_entry7_4
  · change GL 7 (5 : Fin 24) = 0
    exact GL_entry7_5
  · change GL 7 (6 : Fin 24) = 0
    exact GL_entry7_6
  · change GL 7 (7 : Fin 24) = -1
    exact GL_entry7_7
  · change GL 7 (8 : Fin 24) = 0
    exact GL_entry7_8
  · change GL 7 (9 : Fin 24) = 0
    exact GL_entry7_9
  · change GL 7 (10 : Fin 24) = 0
    exact GL_entry7_10
  · change GL 7 (11 : Fin 24) = 0
    exact GL_entry7_11
  · change GL 7 (12 : Fin 24) = 0
    exact GL_entry7_12
  · change GL 7 (13 : Fin 24) = 0
    exact GL_entry7_13
  · change GL 7 (14 : Fin 24) = 0
    exact GL_entry7_14
  · change GL 7 (15 : Fin 24) = 0
    exact GL_entry7_15
  · change GL 7 (16 : Fin 24) = 0
    exact GL_entry7_16
  · change GL 7 (17 : Fin 24) = 0
    exact GL_entry7_17
  · change GL 7 (18 : Fin 24) = 0
    exact GL_entry7_18
  · change GL 7 (19 : Fin 24) = 0
    exact GL_entry7_19
  · change GL 7 (20 : Fin 24) = 0
    exact GL_entry7_20
  · change GL 7 (21 : Fin 24) = 0
    exact GL_entry7_21
  · change GL 7 (22 : Fin 24) = 0
    exact GL_entry7_22
  · change GL 7 (23 : Fin 24) = -1
    exact GL_entry7_23
theorem LL_entry6_0 : LL (6 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor6, fibre_anchor0, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_1 : LL (6 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor6, fibre_anchor1, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_2 : LL (6 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor6, fibre_anchor2, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_3 : LL (6 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor6, fibre_anchor3, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_4 : LL (6 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor6, fibre_anchor4, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_5 : LL (6 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor6, fibre_anchor5, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_6 : LL (6 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_7 : LL (6 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_8 : LL (6 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor8, fibre_anchor6, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_9 : LL (6 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor9, fibre_anchor6, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_10 : LL (6 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor10, fibre_anchor6, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_11 : LL (6 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor11, fibre_anchor6, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_12 : LL (6 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor12, fibre_anchor6, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_13 : LL (6 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor13, fibre_anchor6, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_14 : LL (6 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor14, fibre_anchor6, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_15 : LL (6 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor15, fibre_anchor6, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_16 : LL (6 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor16, fibre_anchor6, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_17 : LL (6 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor17, fibre_anchor6, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_18 : LL (6 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor18, fibre_anchor6, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_19 : LL (6 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor19, fibre_anchor6, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_20 : LL (6 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor20, fibre_anchor6, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_21 : LL (6 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor21, fibre_anchor6, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_22 : LL (6 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry6_23 : LL (6 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_row6 (c : Fin 24) : LL 6 c = 0 := by
  fin_cases c
  · change LL 6 (0 : Fin 24) = 0
    exact LL_entry6_0
  · change LL 6 (1 : Fin 24) = 0
    exact LL_entry6_1
  · change LL 6 (2 : Fin 24) = 0
    exact LL_entry6_2
  · change LL 6 (3 : Fin 24) = 0
    exact LL_entry6_3
  · change LL 6 (4 : Fin 24) = 0
    exact LL_entry6_4
  · change LL 6 (5 : Fin 24) = 0
    exact LL_entry6_5
  · change LL 6 (6 : Fin 24) = 0
    exact LL_entry6_6
  · change LL 6 (7 : Fin 24) = 0
    exact LL_entry6_7
  · change LL 6 (8 : Fin 24) = 0
    exact LL_entry6_8
  · change LL 6 (9 : Fin 24) = 0
    exact LL_entry6_9
  · change LL 6 (10 : Fin 24) = 0
    exact LL_entry6_10
  · change LL 6 (11 : Fin 24) = 0
    exact LL_entry6_11
  · change LL 6 (12 : Fin 24) = 0
    exact LL_entry6_12
  · change LL 6 (13 : Fin 24) = 0
    exact LL_entry6_13
  · change LL 6 (14 : Fin 24) = 0
    exact LL_entry6_14
  · change LL 6 (15 : Fin 24) = 0
    exact LL_entry6_15
  · change LL 6 (16 : Fin 24) = 0
    exact LL_entry6_16
  · change LL 6 (17 : Fin 24) = 0
    exact LL_entry6_17
  · change LL 6 (18 : Fin 24) = 0
    exact LL_entry6_18
  · change LL 6 (19 : Fin 24) = 0
    exact LL_entry6_19
  · change LL 6 (20 : Fin 24) = 0
    exact LL_entry6_20
  · change LL 6 (21 : Fin 24) = 0
    exact LL_entry6_21
  · change LL 6 (22 : Fin 24) = 0
    exact LL_entry6_22
  · change LL 6 (23 : Fin 24) = 0
    exact LL_entry6_23
theorem LL_entry7_0 : LL (7 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor7, fibre_anchor0, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_1 : LL (7 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor7, fibre_anchor1, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_2 : LL (7 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor7, fibre_anchor2, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_3 : LL (7 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor7, fibre_anchor3, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_4 : LL (7 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor7, fibre_anchor4, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_5 : LL (7 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor7, fibre_anchor5, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_6 : LL (7 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_7 : LL (7 : Fin 24) (7 : Fin 24) = -1 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_8 : LL (7 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor8, fibre_anchor7, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_9 : LL (7 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor9, fibre_anchor7, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_10 : LL (7 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor10, fibre_anchor7, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_11 : LL (7 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor11, fibre_anchor7, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_12 : LL (7 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor12, fibre_anchor7, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_13 : LL (7 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor13, fibre_anchor7, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_14 : LL (7 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor14, fibre_anchor7, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_15 : LL (7 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor15, fibre_anchor7, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_16 : LL (7 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor16, fibre_anchor7, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_17 : LL (7 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor17, fibre_anchor7, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_18 : LL (7 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor18, fibre_anchor7, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_19 : LL (7 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor19, fibre_anchor7, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_20 : LL (7 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor20, fibre_anchor7, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_21 : LL (7 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor21, fibre_anchor7, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_22 : LL (7 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry7_23 : LL (7 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_row7 (c : Fin 24) : LL 7 c = if c = 7 then -1 else 0 := by
  fin_cases c
  · change LL 7 (0 : Fin 24) = 0
    exact LL_entry7_0
  · change LL 7 (1 : Fin 24) = 0
    exact LL_entry7_1
  · change LL 7 (2 : Fin 24) = 0
    exact LL_entry7_2
  · change LL 7 (3 : Fin 24) = 0
    exact LL_entry7_3
  · change LL 7 (4 : Fin 24) = 0
    exact LL_entry7_4
  · change LL 7 (5 : Fin 24) = 0
    exact LL_entry7_5
  · change LL 7 (6 : Fin 24) = 0
    exact LL_entry7_6
  · change LL 7 (7 : Fin 24) = -1
    exact LL_entry7_7
  · change LL 7 (8 : Fin 24) = 0
    exact LL_entry7_8
  · change LL 7 (9 : Fin 24) = 0
    exact LL_entry7_9
  · change LL 7 (10 : Fin 24) = 0
    exact LL_entry7_10
  · change LL 7 (11 : Fin 24) = 0
    exact LL_entry7_11
  · change LL 7 (12 : Fin 24) = 0
    exact LL_entry7_12
  · change LL 7 (13 : Fin 24) = 0
    exact LL_entry7_13
  · change LL 7 (14 : Fin 24) = 0
    exact LL_entry7_14
  · change LL 7 (15 : Fin 24) = 0
    exact LL_entry7_15
  · change LL 7 (16 : Fin 24) = 0
    exact LL_entry7_16
  · change LL 7 (17 : Fin 24) = 0
    exact LL_entry7_17
  · change LL 7 (18 : Fin 24) = 0
    exact LL_entry7_18
  · change LL 7 (19 : Fin 24) = 0
    exact LL_entry7_19
  · change LL 7 (20 : Fin 24) = 0
    exact LL_entry7_20
  · change LL 7 (21 : Fin 24) = 0
    exact LL_entry7_21
  · change LL 7 (22 : Fin 24) = 0
    exact LL_entry7_22
  · change LL 7 (23 : Fin 24) = 0
    exact LL_entry7_23
theorem C4_entry6_0 : C4 (6 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor6, fibre_anchor0, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_1 : C4 (6 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor6, fibre_anchor1, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_2 : C4 (6 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor6, fibre_anchor2, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_3 : C4 (6 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor6, fibre_anchor3, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_4 : C4 (6 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor6, fibre_anchor4, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_5 : C4 (6 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor6, fibre_anchor5, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_6 : C4 (6 : Fin 24) (6 : Fin 24) = 2 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_7 : C4 (6 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_8 : C4 (6 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor8, fibre_anchor6, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_9 : C4 (6 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor9, fibre_anchor6, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_10 : C4 (6 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor10, fibre_anchor6, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_11 : C4 (6 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor11, fibre_anchor6, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_12 : C4 (6 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor12, fibre_anchor6, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_13 : C4 (6 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor13, fibre_anchor6, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_14 : C4 (6 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor14, fibre_anchor6, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_15 : C4 (6 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor15, fibre_anchor6, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_16 : C4 (6 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor16, fibre_anchor6, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_17 : C4 (6 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor17, fibre_anchor6, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_18 : C4 (6 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor18, fibre_anchor6, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_19 : C4 (6 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor19, fibre_anchor6, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_20 : C4 (6 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor20, fibre_anchor6, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_21 : C4 (6 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor21, fibre_anchor6, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_22 : C4 (6 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry6_23 : C4 (6 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_row6 (c : Fin 24) : C4 6 c = if c = 6 then 2 else 0 := by
  fin_cases c
  · change C4 6 (0 : Fin 24) = 0
    exact C4_entry6_0
  · change C4 6 (1 : Fin 24) = 0
    exact C4_entry6_1
  · change C4 6 (2 : Fin 24) = 0
    exact C4_entry6_2
  · change C4 6 (3 : Fin 24) = 0
    exact C4_entry6_3
  · change C4 6 (4 : Fin 24) = 0
    exact C4_entry6_4
  · change C4 6 (5 : Fin 24) = 0
    exact C4_entry6_5
  · change C4 6 (6 : Fin 24) = 2
    exact C4_entry6_6
  · change C4 6 (7 : Fin 24) = 0
    exact C4_entry6_7
  · change C4 6 (8 : Fin 24) = 0
    exact C4_entry6_8
  · change C4 6 (9 : Fin 24) = 0
    exact C4_entry6_9
  · change C4 6 (10 : Fin 24) = 0
    exact C4_entry6_10
  · change C4 6 (11 : Fin 24) = 0
    exact C4_entry6_11
  · change C4 6 (12 : Fin 24) = 0
    exact C4_entry6_12
  · change C4 6 (13 : Fin 24) = 0
    exact C4_entry6_13
  · change C4 6 (14 : Fin 24) = 0
    exact C4_entry6_14
  · change C4 6 (15 : Fin 24) = 0
    exact C4_entry6_15
  · change C4 6 (16 : Fin 24) = 0
    exact C4_entry6_16
  · change C4 6 (17 : Fin 24) = 0
    exact C4_entry6_17
  · change C4 6 (18 : Fin 24) = 0
    exact C4_entry6_18
  · change C4 6 (19 : Fin 24) = 0
    exact C4_entry6_19
  · change C4 6 (20 : Fin 24) = 0
    exact C4_entry6_20
  · change C4 6 (21 : Fin 24) = 0
    exact C4_entry6_21
  · change C4 6 (22 : Fin 24) = 0
    exact C4_entry6_22
  · change C4 6 (23 : Fin 24) = 0
    exact C4_entry6_23
theorem C4_entry7_0 : C4 (7 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor7, fibre_anchor0, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_1 : C4 (7 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor7, fibre_anchor1, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_2 : C4 (7 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor7, fibre_anchor2, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_3 : C4 (7 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor7, fibre_anchor3, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_4 : C4 (7 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor7, fibre_anchor4, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_5 : C4 (7 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor7, fibre_anchor5, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_6 : C4 (7 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_7 : C4 (7 : Fin 24) (7 : Fin 24) = 2 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_8 : C4 (7 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor8, fibre_anchor7, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_9 : C4 (7 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor9, fibre_anchor7, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_10 : C4 (7 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor10, fibre_anchor7, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_11 : C4 (7 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor11, fibre_anchor7, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_12 : C4 (7 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor12, fibre_anchor7, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_13 : C4 (7 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor13, fibre_anchor7, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_14 : C4 (7 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor14, fibre_anchor7, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_15 : C4 (7 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor15, fibre_anchor7, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_16 : C4 (7 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor16, fibre_anchor7, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_17 : C4 (7 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor17, fibre_anchor7, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_18 : C4 (7 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor18, fibre_anchor7, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_19 : C4 (7 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor19, fibre_anchor7, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_20 : C4 (7 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor20, fibre_anchor7, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_21 : C4 (7 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor21, fibre_anchor7, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_22 : C4 (7 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry7_23 : C4 (7 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_row7 (c : Fin 24) : C4 7 c = if c = 7 then 2 else 0 := by
  fin_cases c
  · change C4 7 (0 : Fin 24) = 0
    exact C4_entry7_0
  · change C4 7 (1 : Fin 24) = 0
    exact C4_entry7_1
  · change C4 7 (2 : Fin 24) = 0
    exact C4_entry7_2
  · change C4 7 (3 : Fin 24) = 0
    exact C4_entry7_3
  · change C4 7 (4 : Fin 24) = 0
    exact C4_entry7_4
  · change C4 7 (5 : Fin 24) = 0
    exact C4_entry7_5
  · change C4 7 (6 : Fin 24) = 0
    exact C4_entry7_6
  · change C4 7 (7 : Fin 24) = 2
    exact C4_entry7_7
  · change C4 7 (8 : Fin 24) = 0
    exact C4_entry7_8
  · change C4 7 (9 : Fin 24) = 0
    exact C4_entry7_9
  · change C4 7 (10 : Fin 24) = 0
    exact C4_entry7_10
  · change C4 7 (11 : Fin 24) = 0
    exact C4_entry7_11
  · change C4 7 (12 : Fin 24) = 0
    exact C4_entry7_12
  · change C4 7 (13 : Fin 24) = 0
    exact C4_entry7_13
  · change C4 7 (14 : Fin 24) = 0
    exact C4_entry7_14
  · change C4 7 (15 : Fin 24) = 0
    exact C4_entry7_15
  · change C4 7 (16 : Fin 24) = 0
    exact C4_entry7_16
  · change C4 7 (17 : Fin 24) = 0
    exact C4_entry7_17
  · change C4 7 (18 : Fin 24) = 0
    exact C4_entry7_18
  · change C4 7 (19 : Fin 24) = 0
    exact C4_entry7_19
  · change C4 7 (20 : Fin 24) = 0
    exact C4_entry7_20
  · change C4 7 (21 : Fin 24) = 0
    exact C4_entry7_21
  · change C4 7 (22 : Fin 24) = 0
    exact C4_entry7_22
  · change C4 7 (23 : Fin 24) = 0
    exact C4_entry7_23
theorem C2_entry6_0 : C2 (6 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor6, fibre_anchor0, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_1 : C2 (6 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor6, fibre_anchor1, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_2 : C2 (6 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor6, fibre_anchor2, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_3 : C2 (6 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor6, fibre_anchor3, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_4 : C2 (6 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor6, fibre_anchor4, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_5 : C2 (6 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor6, fibre_anchor5, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_6 : C2 (6 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_7 : C2 (6 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_8 : C2 (6 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor8, fibre_anchor6, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_9 : C2 (6 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor9, fibre_anchor6, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_10 : C2 (6 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor10, fibre_anchor6, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_11 : C2 (6 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor11, fibre_anchor6, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_12 : C2 (6 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor12, fibre_anchor6, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_13 : C2 (6 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor13, fibre_anchor6, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_14 : C2 (6 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor14, fibre_anchor6, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_15 : C2 (6 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor15, fibre_anchor6, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_16 : C2 (6 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor16, fibre_anchor6, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_17 : C2 (6 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor17, fibre_anchor6, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_18 : C2 (6 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor18, fibre_anchor6, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_19 : C2 (6 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor19, fibre_anchor6, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_20 : C2 (6 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor20, fibre_anchor6, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_21 : C2 (6 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor21, fibre_anchor6, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_22 : C2 (6 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry6_23 : C2 (6 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_row6 (c : Fin 24) : C2 6 c = 0 := by
  fin_cases c
  · change C2 6 (0 : Fin 24) = 0
    exact C2_entry6_0
  · change C2 6 (1 : Fin 24) = 0
    exact C2_entry6_1
  · change C2 6 (2 : Fin 24) = 0
    exact C2_entry6_2
  · change C2 6 (3 : Fin 24) = 0
    exact C2_entry6_3
  · change C2 6 (4 : Fin 24) = 0
    exact C2_entry6_4
  · change C2 6 (5 : Fin 24) = 0
    exact C2_entry6_5
  · change C2 6 (6 : Fin 24) = 0
    exact C2_entry6_6
  · change C2 6 (7 : Fin 24) = 0
    exact C2_entry6_7
  · change C2 6 (8 : Fin 24) = 0
    exact C2_entry6_8
  · change C2 6 (9 : Fin 24) = 0
    exact C2_entry6_9
  · change C2 6 (10 : Fin 24) = 0
    exact C2_entry6_10
  · change C2 6 (11 : Fin 24) = 0
    exact C2_entry6_11
  · change C2 6 (12 : Fin 24) = 0
    exact C2_entry6_12
  · change C2 6 (13 : Fin 24) = 0
    exact C2_entry6_13
  · change C2 6 (14 : Fin 24) = 0
    exact C2_entry6_14
  · change C2 6 (15 : Fin 24) = 0
    exact C2_entry6_15
  · change C2 6 (16 : Fin 24) = 0
    exact C2_entry6_16
  · change C2 6 (17 : Fin 24) = 0
    exact C2_entry6_17
  · change C2 6 (18 : Fin 24) = 0
    exact C2_entry6_18
  · change C2 6 (19 : Fin 24) = 0
    exact C2_entry6_19
  · change C2 6 (20 : Fin 24) = 0
    exact C2_entry6_20
  · change C2 6 (21 : Fin 24) = 0
    exact C2_entry6_21
  · change C2 6 (22 : Fin 24) = 0
    exact C2_entry6_22
  · change C2 6 (23 : Fin 24) = 0
    exact C2_entry6_23
theorem C2_entry7_0 : C2 (7 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor7, fibre_anchor0, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_1 : C2 (7 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor7, fibre_anchor1, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_2 : C2 (7 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor7, fibre_anchor2, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_3 : C2 (7 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor7, fibre_anchor3, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_4 : C2 (7 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor7, fibre_anchor4, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_5 : C2 (7 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor7, fibre_anchor5, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_6 : C2 (7 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_7 : C2 (7 : Fin 24) (7 : Fin 24) = 8 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_8 : C2 (7 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor8, fibre_anchor7, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_9 : C2 (7 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor9, fibre_anchor7, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_10 : C2 (7 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor10, fibre_anchor7, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_11 : C2 (7 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor11, fibre_anchor7, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_12 : C2 (7 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor12, fibre_anchor7, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_13 : C2 (7 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor13, fibre_anchor7, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_14 : C2 (7 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor14, fibre_anchor7, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_15 : C2 (7 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor15, fibre_anchor7, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_16 : C2 (7 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor16, fibre_anchor7, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_17 : C2 (7 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor17, fibre_anchor7, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_18 : C2 (7 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor18, fibre_anchor7, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_19 : C2 (7 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor19, fibre_anchor7, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_20 : C2 (7 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor20, fibre_anchor7, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_21 : C2 (7 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor21, fibre_anchor7, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_22 : C2 (7 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry7_23 : C2 (7 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_row7 (c : Fin 24) : C2 7 c = if c = 7 then 8 else 0 := by
  fin_cases c
  · change C2 7 (0 : Fin 24) = 0
    exact C2_entry7_0
  · change C2 7 (1 : Fin 24) = 0
    exact C2_entry7_1
  · change C2 7 (2 : Fin 24) = 0
    exact C2_entry7_2
  · change C2 7 (3 : Fin 24) = 0
    exact C2_entry7_3
  · change C2 7 (4 : Fin 24) = 0
    exact C2_entry7_4
  · change C2 7 (5 : Fin 24) = 0
    exact C2_entry7_5
  · change C2 7 (6 : Fin 24) = 0
    exact C2_entry7_6
  · change C2 7 (7 : Fin 24) = 8
    exact C2_entry7_7
  · change C2 7 (8 : Fin 24) = 0
    exact C2_entry7_8
  · change C2 7 (9 : Fin 24) = 0
    exact C2_entry7_9
  · change C2 7 (10 : Fin 24) = 0
    exact C2_entry7_10
  · change C2 7 (11 : Fin 24) = 0
    exact C2_entry7_11
  · change C2 7 (12 : Fin 24) = 0
    exact C2_entry7_12
  · change C2 7 (13 : Fin 24) = 0
    exact C2_entry7_13
  · change C2 7 (14 : Fin 24) = 0
    exact C2_entry7_14
  · change C2 7 (15 : Fin 24) = 0
    exact C2_entry7_15
  · change C2 7 (16 : Fin 24) = 0
    exact C2_entry7_16
  · change C2 7 (17 : Fin 24) = 0
    exact C2_entry7_17
  · change C2 7 (18 : Fin 24) = 0
    exact C2_entry7_18
  · change C2 7 (19 : Fin 24) = 0
    exact C2_entry7_19
  · change C2 7 (20 : Fin 24) = 0
    exact C2_entry7_20
  · change C2 7 (21 : Fin 24) = 0
    exact C2_entry7_21
  · change C2 7 (22 : Fin 24) = 0
    exact C2_entry7_22
  · change C2 7 (23 : Fin 24) = 0
    exact C2_entry7_23
theorem C1_entry6_0 : C1 (6 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor6, fibre_anchor0, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_1 : C1 (6 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor6, fibre_anchor1, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_2 : C1 (6 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor6, fibre_anchor2, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_3 : C1 (6 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor6, fibre_anchor3, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_4 : C1 (6 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor6, fibre_anchor4, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_5 : C1 (6 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor6, fibre_anchor5, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_6 : C1 (6 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_7 : C1 (6 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_8 : C1 (6 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor8, fibre_anchor6, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_9 : C1 (6 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor9, fibre_anchor6, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_10 : C1 (6 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor10, fibre_anchor6, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_11 : C1 (6 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor11, fibre_anchor6, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_12 : C1 (6 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor12, fibre_anchor6, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_13 : C1 (6 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor13, fibre_anchor6, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_14 : C1 (6 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor14, fibre_anchor6, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_15 : C1 (6 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor15, fibre_anchor6, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_16 : C1 (6 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor16, fibre_anchor6, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_17 : C1 (6 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor17, fibre_anchor6, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_18 : C1 (6 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor18, fibre_anchor6, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_19 : C1 (6 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor19, fibre_anchor6, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_20 : C1 (6 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor20, fibre_anchor6, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_21 : C1 (6 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor21, fibre_anchor6, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_22 : C1 (6 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry6_23 : C1 (6 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_row6 (c : Fin 24) : C1 6 c = 0 := by
  fin_cases c
  · change C1 6 (0 : Fin 24) = 0
    exact C1_entry6_0
  · change C1 6 (1 : Fin 24) = 0
    exact C1_entry6_1
  · change C1 6 (2 : Fin 24) = 0
    exact C1_entry6_2
  · change C1 6 (3 : Fin 24) = 0
    exact C1_entry6_3
  · change C1 6 (4 : Fin 24) = 0
    exact C1_entry6_4
  · change C1 6 (5 : Fin 24) = 0
    exact C1_entry6_5
  · change C1 6 (6 : Fin 24) = 0
    exact C1_entry6_6
  · change C1 6 (7 : Fin 24) = 0
    exact C1_entry6_7
  · change C1 6 (8 : Fin 24) = 0
    exact C1_entry6_8
  · change C1 6 (9 : Fin 24) = 0
    exact C1_entry6_9
  · change C1 6 (10 : Fin 24) = 0
    exact C1_entry6_10
  · change C1 6 (11 : Fin 24) = 0
    exact C1_entry6_11
  · change C1 6 (12 : Fin 24) = 0
    exact C1_entry6_12
  · change C1 6 (13 : Fin 24) = 0
    exact C1_entry6_13
  · change C1 6 (14 : Fin 24) = 0
    exact C1_entry6_14
  · change C1 6 (15 : Fin 24) = 0
    exact C1_entry6_15
  · change C1 6 (16 : Fin 24) = 0
    exact C1_entry6_16
  · change C1 6 (17 : Fin 24) = 0
    exact C1_entry6_17
  · change C1 6 (18 : Fin 24) = 0
    exact C1_entry6_18
  · change C1 6 (19 : Fin 24) = 0
    exact C1_entry6_19
  · change C1 6 (20 : Fin 24) = 0
    exact C1_entry6_20
  · change C1 6 (21 : Fin 24) = 0
    exact C1_entry6_21
  · change C1 6 (22 : Fin 24) = 0
    exact C1_entry6_22
  · change C1 6 (23 : Fin 24) = 0
    exact C1_entry6_23
theorem C1_entry7_0 : C1 (7 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor7, fibre_anchor0, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_1 : C1 (7 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor7, fibre_anchor1, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_2 : C1 (7 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor7, fibre_anchor2, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_3 : C1 (7 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor7, fibre_anchor3, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_4 : C1 (7 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor7, fibre_anchor4, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_5 : C1 (7 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor7, fibre_anchor5, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_6 : C1 (7 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_7 : C1 (7 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_8 : C1 (7 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor8, fibre_anchor7, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_9 : C1 (7 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor9, fibre_anchor7, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_10 : C1 (7 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor10, fibre_anchor7, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_11 : C1 (7 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor11, fibre_anchor7, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_12 : C1 (7 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor12, fibre_anchor7, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_13 : C1 (7 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor13, fibre_anchor7, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_14 : C1 (7 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor14, fibre_anchor7, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_15 : C1 (7 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor15, fibre_anchor7, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_16 : C1 (7 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor16, fibre_anchor7, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_17 : C1 (7 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor17, fibre_anchor7, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_18 : C1 (7 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor18, fibre_anchor7, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_19 : C1 (7 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor19, fibre_anchor7, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_20 : C1 (7 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor20, fibre_anchor7, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_21 : C1 (7 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor21, fibre_anchor7, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_22 : C1 (7 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry7_23 : C1 (7 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_row7 (c : Fin 24) : C1 7 c = 0 := by
  fin_cases c
  · change C1 7 (0 : Fin 24) = 0
    exact C1_entry7_0
  · change C1 7 (1 : Fin 24) = 0
    exact C1_entry7_1
  · change C1 7 (2 : Fin 24) = 0
    exact C1_entry7_2
  · change C1 7 (3 : Fin 24) = 0
    exact C1_entry7_3
  · change C1 7 (4 : Fin 24) = 0
    exact C1_entry7_4
  · change C1 7 (5 : Fin 24) = 0
    exact C1_entry7_5
  · change C1 7 (6 : Fin 24) = 0
    exact C1_entry7_6
  · change C1 7 (7 : Fin 24) = 0
    exact C1_entry7_7
  · change C1 7 (8 : Fin 24) = 0
    exact C1_entry7_8
  · change C1 7 (9 : Fin 24) = 0
    exact C1_entry7_9
  · change C1 7 (10 : Fin 24) = 0
    exact C1_entry7_10
  · change C1 7 (11 : Fin 24) = 0
    exact C1_entry7_11
  · change C1 7 (12 : Fin 24) = 0
    exact C1_entry7_12
  · change C1 7 (13 : Fin 24) = 0
    exact C1_entry7_13
  · change C1 7 (14 : Fin 24) = 0
    exact C1_entry7_14
  · change C1 7 (15 : Fin 24) = 0
    exact C1_entry7_15
  · change C1 7 (16 : Fin 24) = 0
    exact C1_entry7_16
  · change C1 7 (17 : Fin 24) = 0
    exact C1_entry7_17
  · change C1 7 (18 : Fin 24) = 0
    exact C1_entry7_18
  · change C1 7 (19 : Fin 24) = 0
    exact C1_entry7_19
  · change C1 7 (20 : Fin 24) = 0
    exact C1_entry7_20
  · change C1 7 (21 : Fin 24) = 0
    exact C1_entry7_21
  · change C1 7 (22 : Fin 24) = 0
    exact C1_entry7_22
  · change C1 7 (23 : Fin 24) = 0
    exact C1_entry7_23
theorem C0_entry6_0 : C0 (6 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor6, fibre_anchor0, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_1 : C0 (6 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor6, fibre_anchor1, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_2 : C0 (6 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor6, fibre_anchor2, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_3 : C0 (6 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor6, fibre_anchor3, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_4 : C0 (6 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor6, fibre_anchor4, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_5 : C0 (6 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor6, fibre_anchor5, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_6 : C0 (6 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, fibre_anchor6, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_7 : C0 (6 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_8 : C0 (6 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor8, fibre_anchor6, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_9 : C0 (6 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor9, fibre_anchor6, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_10 : C0 (6 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor10, fibre_anchor6, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_11 : C0 (6 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor11, fibre_anchor6, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_12 : C0 (6 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor12, fibre_anchor6, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_13 : C0 (6 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor13, fibre_anchor6, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_14 : C0 (6 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor14, fibre_anchor6, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_15 : C0 (6 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor15, fibre_anchor6, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_16 : C0 (6 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor16, fibre_anchor6, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_17 : C0 (6 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor17, fibre_anchor6, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_18 : C0 (6 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor18, fibre_anchor6, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_19 : C0 (6 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor19, fibre_anchor6, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_20 : C0 (6 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor20, fibre_anchor6, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_21 : C0 (6 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor21, fibre_anchor6, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_0, factor_adT_adXf_0_0, factor_adT_adYf_0_0, factor_adXf_adT_0_0, factor_adXf_adXf_0_0, factor_adXf_adYf_0_0, factor_adYf_adT_0_0, factor_adYf_adXf_0_0, factor_adYf_adYf_0_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_22 : C0 (6 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_1, factor_adT_adXf_0_1, factor_adT_adYf_0_1, factor_adXf_adT_0_1, factor_adXf_adXf_0_1, factor_adXf_adYf_0_1, factor_adYf_adT_0_1, factor_adYf_adXf_0_1, factor_adYf_adYf_0_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry6_23 : C0 (6 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_0_2, factor_adT_adXf_0_2, factor_adT_adYf_0_2, factor_adXf_adT_0_2, factor_adXf_adXf_0_2, factor_adXf_adYf_0_2, factor_adYf_adT_0_2, factor_adYf_adXf_0_2, factor_adYf_adYf_0_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_row6 (c : Fin 24) : C0 6 c = 0 := by
  fin_cases c
  · change C0 6 (0 : Fin 24) = 0
    exact C0_entry6_0
  · change C0 6 (1 : Fin 24) = 0
    exact C0_entry6_1
  · change C0 6 (2 : Fin 24) = 0
    exact C0_entry6_2
  · change C0 6 (3 : Fin 24) = 0
    exact C0_entry6_3
  · change C0 6 (4 : Fin 24) = 0
    exact C0_entry6_4
  · change C0 6 (5 : Fin 24) = 0
    exact C0_entry6_5
  · change C0 6 (6 : Fin 24) = 0
    exact C0_entry6_6
  · change C0 6 (7 : Fin 24) = 0
    exact C0_entry6_7
  · change C0 6 (8 : Fin 24) = 0
    exact C0_entry6_8
  · change C0 6 (9 : Fin 24) = 0
    exact C0_entry6_9
  · change C0 6 (10 : Fin 24) = 0
    exact C0_entry6_10
  · change C0 6 (11 : Fin 24) = 0
    exact C0_entry6_11
  · change C0 6 (12 : Fin 24) = 0
    exact C0_entry6_12
  · change C0 6 (13 : Fin 24) = 0
    exact C0_entry6_13
  · change C0 6 (14 : Fin 24) = 0
    exact C0_entry6_14
  · change C0 6 (15 : Fin 24) = 0
    exact C0_entry6_15
  · change C0 6 (16 : Fin 24) = 0
    exact C0_entry6_16
  · change C0 6 (17 : Fin 24) = 0
    exact C0_entry6_17
  · change C0 6 (18 : Fin 24) = 0
    exact C0_entry6_18
  · change C0 6 (19 : Fin 24) = 0
    exact C0_entry6_19
  · change C0 6 (20 : Fin 24) = 0
    exact C0_entry6_20
  · change C0 6 (21 : Fin 24) = 0
    exact C0_entry6_21
  · change C0 6 (22 : Fin 24) = 0
    exact C0_entry6_22
  · change C0 6 (23 : Fin 24) = 0
    exact C0_entry6_23
theorem C0_entry7_0 : C0 (7 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor7, fibre_anchor0, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_1 : C0 (7 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor7, fibre_anchor1, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_2 : C0 (7 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor7, fibre_anchor2, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_0, factor_Kmat0_Kmat1_2_0, factor_Kmat0_Kmat2_2_0, factor_Kmat1_Kmat0_2_0, factor_Kmat1_Kmat1_2_0, factor_Kmat1_Kmat2_2_0, factor_Kmat2_Kmat0_2_0, factor_Kmat2_Kmat1_2_0, factor_Kmat2_Kmat2_2_0, factor_Nx_Kmat0_2_0, factor_Nx_Kmat1_2_0, factor_Nx_Kmat2_2_0, factor_Nw_Kmat0_2_0, factor_Nw_Kmat1_2_0, factor_Nw_Kmat2_2_0, factor_Nx_Nw_2_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_3 : C0 (7 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor7, fibre_anchor3, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_4 : C0 (7 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor7, fibre_anchor4, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_5 : C0 (7 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor7, fibre_anchor5, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_1, factor_Kmat0_Kmat1_2_1, factor_Kmat0_Kmat2_2_1, factor_Kmat1_Kmat0_2_1, factor_Kmat1_Kmat1_2_1, factor_Kmat1_Kmat2_2_1, factor_Kmat2_Kmat0_2_1, factor_Kmat2_Kmat1_2_1, factor_Kmat2_Kmat2_2_1, factor_Nx_Kmat0_2_1, factor_Nx_Kmat1_2_1, factor_Nx_Kmat2_2_1, factor_Nw_Kmat0_2_1, factor_Nw_Kmat1_2_1, factor_Nw_Kmat2_2_1, factor_Nx_Nw_2_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_6 : C0 (7 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor7, fibre_anchor6, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_7 : C0 (7 : Fin 24) (7 : Fin 24) = 16 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, fibre_anchor7, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_8 : C0 (7 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor8, fibre_anchor7, fibre_anchor8, j_table]
  try simp only [factor_Kmat0_Kmat0_2_2, factor_Kmat0_Kmat1_2_2, factor_Kmat0_Kmat2_2_2, factor_Kmat1_Kmat0_2_2, factor_Kmat1_Kmat1_2_2, factor_Kmat1_Kmat2_2_2, factor_Kmat2_Kmat0_2_2, factor_Kmat2_Kmat1_2_2, factor_Kmat2_Kmat2_2_2, factor_Nx_Kmat0_2_2, factor_Nx_Kmat1_2_2, factor_Nx_Kmat2_2_2, factor_Nw_Kmat0_2_2, factor_Nw_Kmat1_2_2, factor_Nw_Kmat2_2_2, factor_Nx_Nw_2_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_9 : C0 (7 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor9, fibre_anchor7, fibre_anchor9, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_10 : C0 (7 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor10, fibre_anchor7, fibre_anchor10, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_11 : C0 (7 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor11, fibre_anchor7, fibre_anchor11, j_table]
  try simp only [factor_Kmat0_Kmat0_2_3, factor_Kmat0_Kmat1_2_3, factor_Kmat0_Kmat2_2_3, factor_Kmat1_Kmat0_2_3, factor_Kmat1_Kmat1_2_3, factor_Kmat1_Kmat2_2_3, factor_Kmat2_Kmat0_2_3, factor_Kmat2_Kmat1_2_3, factor_Kmat2_Kmat2_2_3, factor_Nx_Kmat0_2_3, factor_Nx_Kmat1_2_3, factor_Nx_Kmat2_2_3, factor_Nw_Kmat0_2_3, factor_Nw_Kmat1_2_3, factor_Nw_Kmat2_2_3, factor_Nx_Nw_2_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_12 : C0 (7 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor12, fibre_anchor7, fibre_anchor12, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_13 : C0 (7 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor13, fibre_anchor7, fibre_anchor13, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_14 : C0 (7 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor14, fibre_anchor7, fibre_anchor14, j_table]
  try simp only [factor_Kmat0_Kmat0_2_4, factor_Kmat0_Kmat1_2_4, factor_Kmat0_Kmat2_2_4, factor_Kmat1_Kmat0_2_4, factor_Kmat1_Kmat1_2_4, factor_Kmat1_Kmat2_2_4, factor_Kmat2_Kmat0_2_4, factor_Kmat2_Kmat1_2_4, factor_Kmat2_Kmat2_2_4, factor_Nx_Kmat0_2_4, factor_Nx_Kmat1_2_4, factor_Nx_Kmat2_2_4, factor_Nw_Kmat0_2_4, factor_Nw_Kmat1_2_4, factor_Nw_Kmat2_2_4, factor_Nx_Nw_2_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_15 : C0 (7 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor15, fibre_anchor7, fibre_anchor15, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_16 : C0 (7 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor16, fibre_anchor7, fibre_anchor16, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_17 : C0 (7 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor17, fibre_anchor7, fibre_anchor17, j_table]
  try simp only [factor_Kmat0_Kmat0_2_5, factor_Kmat0_Kmat1_2_5, factor_Kmat0_Kmat2_2_5, factor_Kmat1_Kmat0_2_5, factor_Kmat1_Kmat1_2_5, factor_Kmat1_Kmat2_2_5, factor_Kmat2_Kmat0_2_5, factor_Kmat2_Kmat1_2_5, factor_Kmat2_Kmat2_2_5, factor_Nx_Kmat0_2_5, factor_Nx_Kmat1_2_5, factor_Nx_Kmat2_2_5, factor_Nw_Kmat0_2_5, factor_Nw_Kmat1_2_5, factor_Nw_Kmat2_2_5, factor_Nx_Nw_2_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_18 : C0 (7 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor18, fibre_anchor7, fibre_anchor18, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_19 : C0 (7 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor19, fibre_anchor7, fibre_anchor19, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_20 : C0 (7 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor20, fibre_anchor7, fibre_anchor20, j_table]
  try simp only [factor_Kmat0_Kmat0_2_6, factor_Kmat0_Kmat1_2_6, factor_Kmat0_Kmat2_2_6, factor_Kmat1_Kmat0_2_6, factor_Kmat1_Kmat1_2_6, factor_Kmat1_Kmat2_2_6, factor_Kmat2_Kmat0_2_6, factor_Kmat2_Kmat1_2_6, factor_Kmat2_Kmat2_2_6, factor_Nx_Kmat0_2_6, factor_Nx_Kmat1_2_6, factor_Nx_Kmat2_2_6, factor_Nw_Kmat0_2_6, factor_Nw_Kmat1_2_6, factor_Nw_Kmat2_2_6, factor_Nx_Nw_2_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_21 : C0 (7 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor21, fibre_anchor7, fibre_anchor21, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_22 : C0 (7 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry7_23 : C0 (7 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_2_7, factor_Kmat0_Kmat1_2_7, factor_Kmat0_Kmat2_2_7, factor_Kmat1_Kmat0_2_7, factor_Kmat1_Kmat1_2_7, factor_Kmat1_Kmat2_2_7, factor_Kmat2_Kmat0_2_7, factor_Kmat2_Kmat1_2_7, factor_Kmat2_Kmat2_2_7, factor_Nx_Kmat0_2_7, factor_Nx_Kmat1_2_7, factor_Nx_Kmat2_2_7, factor_Nw_Kmat0_2_7, factor_Nw_Kmat1_2_7, factor_Nw_Kmat2_2_7, factor_Nx_Nw_2_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_row7 (c : Fin 24) : C0 7 c = if c = 7 then 16 else 0 := by
  fin_cases c
  · change C0 7 (0 : Fin 24) = 0
    exact C0_entry7_0
  · change C0 7 (1 : Fin 24) = 0
    exact C0_entry7_1
  · change C0 7 (2 : Fin 24) = 0
    exact C0_entry7_2
  · change C0 7 (3 : Fin 24) = 0
    exact C0_entry7_3
  · change C0 7 (4 : Fin 24) = 0
    exact C0_entry7_4
  · change C0 7 (5 : Fin 24) = 0
    exact C0_entry7_5
  · change C0 7 (6 : Fin 24) = 0
    exact C0_entry7_6
  · change C0 7 (7 : Fin 24) = 16
    exact C0_entry7_7
  · change C0 7 (8 : Fin 24) = 0
    exact C0_entry7_8
  · change C0 7 (9 : Fin 24) = 0
    exact C0_entry7_9
  · change C0 7 (10 : Fin 24) = 0
    exact C0_entry7_10
  · change C0 7 (11 : Fin 24) = 0
    exact C0_entry7_11
  · change C0 7 (12 : Fin 24) = 0
    exact C0_entry7_12
  · change C0 7 (13 : Fin 24) = 0
    exact C0_entry7_13
  · change C0 7 (14 : Fin 24) = 0
    exact C0_entry7_14
  · change C0 7 (15 : Fin 24) = 0
    exact C0_entry7_15
  · change C0 7 (16 : Fin 24) = 0
    exact C0_entry7_16
  · change C0 7 (17 : Fin 24) = 0
    exact C0_entry7_17
  · change C0 7 (18 : Fin 24) = 0
    exact C0_entry7_18
  · change C0 7 (19 : Fin 24) = 0
    exact C0_entry7_19
  · change C0 7 (20 : Fin 24) = 0
    exact C0_entry7_20
  · change C0 7 (21 : Fin 24) = 0
    exact C0_entry7_21
  · change C0 7 (22 : Fin 24) = 0
    exact C0_entry7_22
  · change C0 7 (23 : Fin 24) = 0
    exact C0_entry7_23
theorem E_re6 (h : ℝ) (c : Fin 24) : (E h 6 c).re =
    if c = 6 then diag6E h else 0 := by
  simp only [E, gram, Mn_square]
  simp only [Mn, normal_form,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.ofRealHom_eq_coe]
  rw [GG_row6, GL_row6, LL_row6, G_row6, L_row6,
    C4_row6, C2_row6, C1_row6, C0_row6]
  by_cases h6 : c = 6
  · subst c; simp +decide [diag6E, div_eq_mul_inv]; ring
  · simp +decide [h6, Ne.symm h6, div_eq_mul_inv]

theorem E_re7 (h : ℝ) (c : Fin 24) : (E h 7 c).re =
    if c = 7 then diagE h else if c = 23 then -offE h else 0 := by
  simp only [E, gram, Mn_square]
  simp only [Mn, normal_form,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.ofRealHom_eq_coe]
  rw [GG_row7, GL_row7, LL_row7, G_row7, L_row7,
    C4_row7, C2_row7, C1_row7, C0_row7]
  by_cases h7 : c = 7
  · subst c; simp +decide [offE, diagE, div_eq_mul_inv]; ring
  · by_cases h23 : c = 23
    · subst c; simp +decide [offE, diagE, div_eq_mul_inv]; ring
    · simp +decide [h7, h23, Ne.symm h7, div_eq_mul_inv]

theorem E_im6 (h : ℝ) (c : Fin 24) : (E h 6 c).im =
    if c = 21 then -imagA h else 0 := by
  simp only [E, gram, Mn_square]
  simp only [Mn, normal_form,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.ofRealHom_eq_coe]
  rw [G_row6, L_row6]
  by_cases h21 : c = 21
  · subst c; simp +decide [imagA, imagB, div_eq_mul_inv]; ring
  · by_cases hr : c = 6
    · subst c; simp +decide [div_eq_mul_inv]
    · simp +decide [h21, hr, Ne.symm hr, div_eq_mul_inv]

theorem E_im7 (h : ℝ) (c : Fin 24) : (E h 7 c).im =
    if c = 8 then imagB h else if c = 22 then -imagA h else 0 := by
  simp only [E, gram, Mn_square]
  simp only [Mn, normal_form,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.ofRealHom_eq_coe]
  rw [G_row7, L_row7]
  by_cases h8 : c = 8
  · subst c; simp +decide [imagA, imagB, div_eq_mul_inv]; ring
  · by_cases h22 : c = 22
    · subst c; simp +decide [imagA, imagB, div_eq_mul_inv]; ring
    · by_cases hr : c = 7
      · subst c; simp +decide [div_eq_mul_inv]
      · simp +decide [h8, h22, hr, Ne.symm hr, div_eq_mul_inv]

theorem Er_row6 (h : ℝ) (c : Fin 48) : Er h 6 c = if c = 6 then diag6E h else if c = 45 then imagA h else 0 := by
  fin_cases c
  · change (E h 6 (0 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (1 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (2 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (3 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (4 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (5 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (6 : Fin 24)).re = diag6E h
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (7 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (8 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (9 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (10 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (11 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (12 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (13 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (14 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (15 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (16 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (17 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (18 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (19 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (20 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (21 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (22 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (23 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (0 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (1 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (2 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (3 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (4 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (5 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (6 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (7 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (8 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (9 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (10 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (11 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (12 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (13 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (14 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (15 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (16 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (17 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (18 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (19 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (20 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (21 : Fin 24)).im = imagA h
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (22 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change -(E h 6 (23 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
theorem Er_row30 (h : ℝ) (c : Fin 48) : Er h 30 c = if c = 21 then -imagA h else if c = 30 then diag6E h else 0 := by
  fin_cases c
  · change (E h 6 (0 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (1 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (2 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (3 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (4 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (5 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (6 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (7 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (8 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (9 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (10 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (11 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (12 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (13 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (14 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (15 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (16 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (17 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (18 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (19 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (20 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (21 : Fin 24)).im = -imagA h
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (22 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (23 : Fin 24)).im = 0
    rw [E_im6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (0 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (1 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (2 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (3 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (4 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (5 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (6 : Fin 24)).re = diag6E h
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (7 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (8 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (9 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (10 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (11 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (12 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (13 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (14 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (15 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (16 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (17 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (18 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (19 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (20 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (21 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (22 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
  · change (E h 6 (23 : Fin 24)).re = 0
    rw [E_re6]
    simp +decide [Fin.ext_iff]
theorem Er_row7 (h : ℝ) (c : Fin 48) : Er h 7 c = if c = 7 then diagE h else if c = 23 then -offE h else if c = 32 then -imagB h else if c = 46 then imagA h else 0 := by
  fin_cases c
  · change (E h 7 (0 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (1 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (2 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (3 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (4 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (5 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (6 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (7 : Fin 24)).re = diagE h
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (8 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (9 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (10 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (11 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (12 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (13 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (14 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (15 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (16 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (17 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (18 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (19 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (20 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (21 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (22 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (23 : Fin 24)).re = -offE h
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (0 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (1 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (2 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (3 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (4 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (5 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (6 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (7 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (8 : Fin 24)).im = -imagB h
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (9 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (10 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (11 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (12 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (13 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (14 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (15 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (16 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (17 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (18 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (19 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (20 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (21 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (22 : Fin 24)).im = imagA h
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change -(E h 7 (23 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
theorem Er_row31 (h : ℝ) (c : Fin 48) : Er h 31 c = if c = 8 then imagB h else if c = 22 then -imagA h else if c = 31 then diagE h else if c = 47 then -offE h else 0 := by
  fin_cases c
  · change (E h 7 (0 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (1 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (2 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (3 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (4 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (5 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (6 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (7 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (8 : Fin 24)).im = imagB h
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (9 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (10 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (11 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (12 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (13 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (14 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (15 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (16 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (17 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (18 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (19 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (20 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (21 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (22 : Fin 24)).im = -imagA h
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (23 : Fin 24)).im = 0
    rw [E_im7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (0 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (1 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (2 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (3 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (4 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (5 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (6 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (7 : Fin 24)).re = diagE h
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (8 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (9 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (10 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (11 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (12 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (13 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (14 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (15 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (16 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (17 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (18 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (19 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (20 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (21 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (22 : Fin 24)).re = 0
    rw [E_re7]
    simp +decide [Fin.ext_iff]
  · change (E h 7 (23 : Fin 24)).re = -offE h
    rw [E_re7]
    simp +decide [Fin.ext_iff]
theorem literal_low074_mode_2_row_06
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 6 ∨ i.val = 30) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let tab : Fin 8 → B557.Raw3 := ![B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7];
    let Q : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z
      else 0;
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let Fn : Matrix (Fin 24) (Fin 24) ℂ :=
      (Complex.I * (2 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let Mn : Matrix (Fin 24) (Fin 24) ℂ :=
      (2 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
        Complex.I • CPhysOutputHermitianSymmetries134.lift G;
    let E : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) • (Fn.conjTranspose * Fn) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 +
      (2 : ℂ) • Mn - ((h ^ 2 / p h : ℝ) : ℂ) • (Mn * Mn);
    let Er : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases (fun b => (E a b).re) (fun b => -(E a b).im) c)
        (fun a => Fin.addCases (fun b => (E a b).im) (fun b => (E a b).re) c) r;
    Q i j = (16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Er i j := by
  change Q z i j = scale z * Er (hchart z) i j
  rcases hi with hi | hi
  · have hie : i = (6 : Fin 48) := Fin.ext hi
    subst i
    rw [Q_row6, Er_row6]
    simp only [mul_ite, mul_zero, mul_neg,
      ← clear_diag6P z hz0 hz1, ← clear_diagP z hz0 hz1, ← clear_offP z hz0 hz1,
      ← clear_imagAP z hz0 hz1, ← clear_imagBP z hz0 hz1]
  · have hie : i = (30 : Fin 48) := Fin.ext hi
    subst i
    rw [Q_row30, Er_row30]
    simp only [mul_ite, mul_zero, mul_neg,
      ← clear_diag6P z hz0 hz1, ← clear_diagP z hz0 hz1, ← clear_offP z hz0 hz1,
      ← clear_imagAP z hz0 hz1, ← clear_imagBP z hz0 hz1]

theorem literal_low074_mode_2_row_07
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 7 ∨ i.val = 31) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let tab : Fin 8 → B557.Raw3 := ![B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7];
    let Q : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z
      else 0;
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let Fn : Matrix (Fin 24) (Fin 24) ℂ :=
      (Complex.I * (2 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let Mn : Matrix (Fin 24) (Fin 24) ℂ :=
      (2 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
        Complex.I • CPhysOutputHermitianSymmetries134.lift G;
    let E : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) • (Fn.conjTranspose * Fn) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 +
      (2 : ℂ) • Mn - ((h ^ 2 / p h : ℝ) : ℂ) • (Mn * Mn);
    let Er : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases (fun b => (E a b).re) (fun b => -(E a b).im) c)
        (fun a => Fin.addCases (fun b => (E a b).im) (fun b => (E a b).re) c) r;
    Q i j = (16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Er i j := by
  change Q z i j = scale z * Er (hchart z) i j
  rcases hi with hi | hi
  · have hie : i = (7 : Fin 48) := Fin.ext hi
    subst i
    rw [Q_row7, Er_row7]
    simp only [mul_ite, mul_zero, mul_neg,
      ← clear_diag6P z hz0 hz1, ← clear_diagP z hz0 hz1, ← clear_offP z hz0 hz1,
      ← clear_imagAP z hz0 hz1, ← clear_imagBP z hz0 hz1]
  · have hie : i = (31 : Fin 48) := Fin.ext hi
    subst i
    rw [Q_row31, Er_row31]
    simp only [mul_ite, mul_zero, mul_neg,
      ← clear_diag6P z hz0 hz1, ← clear_diagP z hz0 hz1, ← clear_offP z hz0 hz1,
      ← clear_imagAP z hz0 hz1, ← clear_imagBP z hz0 hz1]
end CPhysLow074Mode2Rows06_07Clearing240
