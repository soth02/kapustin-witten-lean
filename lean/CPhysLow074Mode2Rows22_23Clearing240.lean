import CPhysLow074Mode2Rows22_23Algebra240
import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows22_23Clearing240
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
theorem factor_Kmat0_Kmat0_7_0 : (Kmat0 * Kmat0) (7 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat0_7_1 : (Kmat0 * Kmat0) (7 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat0_7_2 : (Kmat0 * Kmat0) (7 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat0_7_3 : (Kmat0 * Kmat0) (7 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat0_7_4 : (Kmat0 * Kmat0) (7 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat0_7_5 : (Kmat0 * Kmat0) (7 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat0_7_6 : (Kmat0 * Kmat0) (7 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat0_7_7 : (Kmat0 * Kmat0) (7 : Fin 8) (7 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = -1
  norm_num
theorem factor_Kmat0_Kmat1_7_0 : (Kmat0 * Kmat1) (7 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat1_7_1 : (Kmat0 * Kmat1) (7 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat1_7_2 : (Kmat0 * Kmat1) (7 : Fin 8) (2 : Fin 8) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 1
  norm_num
theorem factor_Kmat0_Kmat1_7_3 : (Kmat0 * Kmat1) (7 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat1_7_4 : (Kmat0 * Kmat1) (7 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat1_7_5 : (Kmat0 * Kmat1) (7 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat1_7_6 : (Kmat0 * Kmat1) (7 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat1_7_7 : (Kmat0 * Kmat1) (7 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat2_7_0 : (Kmat0 * Kmat2) (7 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat2_7_1 : (Kmat0 * Kmat2) (7 : Fin 8) (1 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = -1
  norm_num
theorem factor_Kmat0_Kmat2_7_2 : (Kmat0 * Kmat2) (7 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat2_7_3 : (Kmat0 * Kmat2) (7 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat2_7_4 : (Kmat0 * Kmat2) (7 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat2_7_5 : (Kmat0 * Kmat2) (7 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat2_7_6 : (Kmat0 * Kmat2) (7 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat0_Kmat2_7_7 : (Kmat0 * Kmat2) (7 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat0_7_0 : (Kmat1 * Kmat0) (7 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat0_7_1 : (Kmat1 * Kmat0) (7 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat0_7_2 : (Kmat1 * Kmat0) (7 : Fin 8) (2 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = -1
  norm_num
theorem factor_Kmat1_Kmat0_7_3 : (Kmat1 * Kmat0) (7 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat0_7_4 : (Kmat1 * Kmat0) (7 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat0_7_5 : (Kmat1 * Kmat0) (7 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat0_7_6 : (Kmat1 * Kmat0) (7 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat0_7_7 : (Kmat1 * Kmat0) (7 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat1_7_0 : (Kmat1 * Kmat1) (7 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat1_7_1 : (Kmat1 * Kmat1) (7 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat1_7_2 : (Kmat1 * Kmat1) (7 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * -1 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat1_7_3 : (Kmat1 * Kmat1) (7 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat1_7_4 : (Kmat1 * Kmat1) (7 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat1_7_5 : (Kmat1 * Kmat1) (7 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat1_7_6 : (Kmat1 * Kmat1) (7 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat1_7_7 : (Kmat1 * Kmat1) (7 : Fin 8) (7 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = -1
  norm_num
theorem factor_Kmat1_Kmat2_7_0 : (Kmat1 * Kmat2) (7 : Fin 8) (0 : Fin 8) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 1
  norm_num
theorem factor_Kmat1_Kmat2_7_1 : (Kmat1 * Kmat2) (7 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat2_7_2 : (Kmat1 * Kmat2) (7 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat2_7_3 : (Kmat1 * Kmat2) (7 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat2_7_4 : (Kmat1 * Kmat2) (7 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat2_7_5 : (Kmat1 * Kmat2) (7 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat2_7_6 : (Kmat1 * Kmat2) (7 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat1_Kmat2_7_7 : (Kmat1 * Kmat2) (7 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (-1 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat0_7_0 : (Kmat2 * Kmat0) (7 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat0_7_1 : (Kmat2 * Kmat0) (7 : Fin 8) (1 : Fin 8) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 1
  norm_num
theorem factor_Kmat2_Kmat0_7_2 : (Kmat2 * Kmat0) (7 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 1 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat0_7_3 : (Kmat2 * Kmat0) (7 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat0_7_4 : (Kmat2 * Kmat0) (7 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat0_7_5 : (Kmat2 * Kmat0) (7 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat0_7_6 : (Kmat2 * Kmat0) (7 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat0_7_7 : (Kmat2 * Kmat0) (7 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat1_7_0 : (Kmat2 * Kmat1) (7 : Fin 8) (0 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = -1
  norm_num
theorem factor_Kmat2_Kmat1_7_1 : (Kmat2 * Kmat1) (7 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat1_7_2 : (Kmat2 * Kmat1) (7 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * -1 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat1_7_3 : (Kmat2 * Kmat1) (7 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat1_7_4 : (Kmat2 * Kmat1) (7 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat1_7_5 : (Kmat2 * Kmat1) (7 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat1_7_6 : (Kmat2 * Kmat1) (7 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat1_7_7 : (Kmat2 * Kmat1) (7 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 1 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat2_7_0 : (Kmat2 * Kmat2) (7 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * -1 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat2_7_1 : (Kmat2 * Kmat2) (7 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat2_7_2 : (Kmat2 * Kmat2) (7 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat2_7_3 : (Kmat2 * Kmat2) (7 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat2_7_4 : (Kmat2 * Kmat2) (7 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat2_7_5 : (Kmat2 * Kmat2) (7 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat2_7_6 : (Kmat2 * Kmat2) (7 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Kmat2_Kmat2_7_7 : (Kmat2 * Kmat2) (7 : Fin 8) (7 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (-1 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = -1
  norm_num
theorem factor_Nx_Kmat0_7_0 : (Nx * Kmat0) (7 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat0_7_1 : (Nx * Kmat0) (7 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat0_7_2 : (Nx * Kmat0) (7 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat0_7_3 : (Nx * Kmat0) (7 : Fin 8) (3 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = -1
  norm_num
theorem factor_Nx_Kmat0_7_4 : (Nx * Kmat0) (7 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat0_7_5 : (Nx * Kmat0) (7 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat0_7_6 : (Nx * Kmat0) (7 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat0_7_7 : (Nx * Kmat0) (7 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat1_7_0 : (Nx * Kmat1) (7 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat1_7_1 : (Nx * Kmat1) (7 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat1_7_2 : (Nx * Kmat1) (7 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat1_7_3 : (Nx * Kmat1) (7 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat1_7_4 : (Nx * Kmat1) (7 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat1_7_5 : (Nx * Kmat1) (7 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat1_7_6 : (Nx * Kmat1) (7 : Fin 8) (6 : Fin 8) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 1
  norm_num
theorem factor_Nx_Kmat1_7_7 : (Nx * Kmat1) (7 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat2_7_0 : (Nx * Kmat2) (7 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat2_7_1 : (Nx * Kmat2) (7 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat2_7_2 : (Nx * Kmat2) (7 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat2_7_3 : (Nx * Kmat2) (7 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat2_7_4 : (Nx * Kmat2) (7 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat2_7_5 : (Nx * Kmat2) (7 : Fin 8) (5 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = -1
  norm_num
theorem factor_Nx_Kmat2_7_6 : (Nx * Kmat2) (7 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Kmat2_7_7 : (Nx * Kmat2) (7 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat0_7_0 : (Nw * Kmat0) (7 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat0_7_1 : (Nw * Kmat0) (7 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat0_7_2 : (Nw * Kmat0) (7 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat0_7_3 : (Nw * Kmat0) (7 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat0_7_4 : (Nw * Kmat0) (7 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat0_7_5 : (Nw * Kmat0) (7 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat0_7_6 : (Nw * Kmat0) (7 : Fin 8) (6 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = -1
  norm_num
theorem factor_Nw_Kmat0_7_7 : (Nw * Kmat0) (7 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat1_7_0 : (Nw * Kmat1) (7 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat1_7_1 : (Nw * Kmat1) (7 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat1_7_2 : (Nw * Kmat1) (7 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat1_7_3 : (Nw * Kmat1) (7 : Fin 8) (3 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = -1
  norm_num
theorem factor_Nw_Kmat1_7_4 : (Nw * Kmat1) (7 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat1_7_5 : (Nw * Kmat1) (7 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat1_7_6 : (Nw * Kmat1) (7 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat1_7_7 : (Nw * Kmat1) (7 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat2_7_0 : (Nw * Kmat2) (7 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat2_7_1 : (Nw * Kmat2) (7 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat2_7_2 : (Nw * Kmat2) (7 : Fin 8) (2 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * -1 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat2_7_3 : (Nw * Kmat2) (7 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * -1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat2_7_4 : (Nw * Kmat2) (7 : Fin 8) (4 : Fin 8) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 1 + (0 * 0 + (0 * 0 + 0)))))))) = 1
  norm_num
theorem factor_Nw_Kmat2_7_5 : (Nw * Kmat2) (7 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (0 * -1 + (1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat2_7_6 : (Nw * Kmat2) (7 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nw_Kmat2_7_7 : (Nw * Kmat2) (7 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Nw_7_0 : (Nx * Nw) (7 : Fin 8) (0 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Nw_7_1 : (Nx * Nw) (7 : Fin 8) (1 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Nw_7_2 : (Nx * Nw) (7 : Fin 8) (2 : Fin 8) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = -1
  norm_num
theorem factor_Nx_Nw_7_3 : (Nx * Nw) (7 : Fin 8) (3 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Nw_7_4 : (Nx * Nw) (7 : Fin 8) (4 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 1 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Nw_7_5 : (Nx * Nw) (7 : Fin 8) (5 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 1 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Nw_7_6 : (Nx * Nw) (7 : Fin 8) (6 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * -1 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + 0)))))))) = 0
  norm_num
theorem factor_Nx_Nw_7_7 : (Nx * Nw) (7 : Fin 8) (7 : Fin 8) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + (0 * 0 + (1 * 0 + (0 * -1 + (0 * 0 + (0 * 0 + 0)))))))) = 0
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
theorem factor_adT_adT_2_0 : (adT * adT) (2 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (1 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adT_adT_2_1 : (adT * adT) (2 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (1 * 0 + (0 * 1 + 0))) = 0
  norm_num
theorem factor_adT_adT_2_2 : (adT * adT) (2 : Fin 3) (2 : Fin 3) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (1 * -1 + (0 * 0 + 0))) = -1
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
theorem factor_adT_adXf_2_0 : (adT * adXf) (2 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (1 * 0 + (0 * -1 + 0))) = 0
  norm_num
theorem factor_adT_adXf_2_1 : (adT * adXf) (2 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (1 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adT_adXf_2_2 : (adT * adXf) (2 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (1 * 0 + (0 * 0 + 0))) = 0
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
theorem factor_adT_adYf_2_0 : (adT * adYf) (2 : Fin 3) (0 : Fin 3) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (1 * 1 + (0 * 0 + 0))) = 1
  norm_num
theorem factor_adT_adYf_2_1 : (adT * adYf) (2 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * -1 + (1 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adT_adYf_2_2 : (adT * adYf) (2 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (1 * 0 + (0 * 0 + 0))) = 0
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
theorem factor_adXf_adT_2_0 : (adXf * adT) (2 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adXf_adT_2_1 : (adXf * adT) (2 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 1 + 0))) = 0
  norm_num
theorem factor_adXf_adT_2_2 : (adXf * adT) (2 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * -1 + (0 * 0 + 0))) = 0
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
theorem factor_adXf_adXf_2_0 : (adXf * adXf) (2 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * -1 + 0))) = 0
  norm_num
theorem factor_adXf_adXf_2_1 : (adXf * adXf) (2 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adXf_adXf_2_2 : (adXf * adXf) (2 : Fin 3) (2 : Fin 3) = -1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 1 + (0 * 0 + (0 * 0 + 0))) = -1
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
theorem factor_adXf_adYf_2_0 : (adXf * adYf) (2 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 1 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adXf_adYf_2_1 : (adXf * adYf) (2 : Fin 3) (1 : Fin 3) = 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * -1 + (0 * 0 + (0 * 0 + 0))) = 1
  norm_num
theorem factor_adXf_adYf_2_2 : (adXf * adYf) (2 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 * 0 + (0 * 0 + (0 * 0 + 0))) = 0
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
theorem factor_adYf_adT_2_0 : (adYf * adT) (2 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adYf_adT_2_1 : (adYf * adT) (2 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 1 + 0))) = 0
  norm_num
theorem factor_adYf_adT_2_2 : (adYf * adT) (2 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * -1 + (0 * 0 + 0))) = 0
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
theorem factor_adYf_adXf_2_0 : (adYf * adXf) (2 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * -1 + 0))) = 0
  norm_num
theorem factor_adYf_adXf_2_1 : (adYf * adXf) (2 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adYf_adXf_2_2 : (adYf * adXf) (2 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 1 + (0 * 0 + (0 * 0 + 0))) = 0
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
theorem factor_adYf_adYf_2_0 : (adYf * adYf) (2 : Fin 3) (0 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 1 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adYf_adYf_2_1 : (adYf * adYf) (2 : Fin 3) (1 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * -1 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num
theorem factor_adYf_adYf_2_2 : (adYf * adYf) (2 : Fin 3) (2 : Fin 3) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 * 0 + (0 * 0 + (0 * 0 + 0))) = 0
  norm_num

theorem G_entry22_0 : G (22 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor22, fibre_anchor0, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_1 : G (22 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor22, fibre_anchor1, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_2 : G (22 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor22, fibre_anchor2, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_3 : G (22 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor22, fibre_anchor3, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_4 : G (22 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor22, fibre_anchor4, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_5 : G (22 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor22, fibre_anchor5, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_6 : G (22 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_7 : G (22 : Fin 24) (7 : Fin 24) = -1 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_8 : G (22 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor22, fibre_anchor8, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_9 : G (22 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor22, fibre_anchor9, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_10 : G (22 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor22, fibre_anchor10, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_11 : G (22 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor22, fibre_anchor11, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_12 : G (22 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor22, fibre_anchor12, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_13 : G (22 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor22, fibre_anchor13, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_14 : G (22 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor22, fibre_anchor14, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_15 : G (22 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor22, fibre_anchor15, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_16 : G (22 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor22, fibre_anchor16, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_17 : G (22 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor22, fibre_anchor17, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_18 : G (22 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor22, fibre_anchor18, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_19 : G (22 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor22, fibre_anchor19, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_20 : G (22 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor22, fibre_anchor20, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_21 : G (22 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor22, fibre_anchor21, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_22 : G (22 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry22_23 : G (22 : Fin 24) (23 : Fin 24) = -1 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_row22 (c : Fin 24) : G 22 c = if c = 7 then -1 else if c = 23 then -1 else 0 := by
  fin_cases c
  · change G 22 (0 : Fin 24) = 0
    exact G_entry22_0
  · change G 22 (1 : Fin 24) = 0
    exact G_entry22_1
  · change G 22 (2 : Fin 24) = 0
    exact G_entry22_2
  · change G 22 (3 : Fin 24) = 0
    exact G_entry22_3
  · change G 22 (4 : Fin 24) = 0
    exact G_entry22_4
  · change G 22 (5 : Fin 24) = 0
    exact G_entry22_5
  · change G 22 (6 : Fin 24) = 0
    exact G_entry22_6
  · change G 22 (7 : Fin 24) = -1
    exact G_entry22_7
  · change G 22 (8 : Fin 24) = 0
    exact G_entry22_8
  · change G 22 (9 : Fin 24) = 0
    exact G_entry22_9
  · change G 22 (10 : Fin 24) = 0
    exact G_entry22_10
  · change G 22 (11 : Fin 24) = 0
    exact G_entry22_11
  · change G 22 (12 : Fin 24) = 0
    exact G_entry22_12
  · change G 22 (13 : Fin 24) = 0
    exact G_entry22_13
  · change G 22 (14 : Fin 24) = 0
    exact G_entry22_14
  · change G 22 (15 : Fin 24) = 0
    exact G_entry22_15
  · change G 22 (16 : Fin 24) = 0
    exact G_entry22_16
  · change G 22 (17 : Fin 24) = 0
    exact G_entry22_17
  · change G 22 (18 : Fin 24) = 0
    exact G_entry22_18
  · change G 22 (19 : Fin 24) = 0
    exact G_entry22_19
  · change G 22 (20 : Fin 24) = 0
    exact G_entry22_20
  · change G 22 (21 : Fin 24) = 0
    exact G_entry22_21
  · change G 22 (22 : Fin 24) = 0
    exact G_entry22_22
  · change G 22 (23 : Fin 24) = -1
    exact G_entry22_23
theorem G_entry23_0 : G (23 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor23, fibre_anchor0, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_1 : G (23 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor23, fibre_anchor1, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_2 : G (23 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor23, fibre_anchor2, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_3 : G (23 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor23, fibre_anchor3, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_4 : G (23 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor23, fibre_anchor4, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_5 : G (23 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor23, fibre_anchor5, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_6 : G (23 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_7 : G (23 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_8 : G (23 : Fin 24) (8 : Fin 24) = -1 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor23, fibre_anchor8, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_9 : G (23 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor23, fibre_anchor9, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_10 : G (23 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor23, fibre_anchor10, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_11 : G (23 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor23, fibre_anchor11, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_12 : G (23 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor23, fibre_anchor12, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_13 : G (23 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor23, fibre_anchor13, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_14 : G (23 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor23, fibre_anchor14, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_15 : G (23 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor23, fibre_anchor15, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_16 : G (23 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor23, fibre_anchor16, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_17 : G (23 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor23, fibre_anchor17, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_18 : G (23 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor23, fibre_anchor18, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_19 : G (23 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor23, fibre_anchor19, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_20 : G (23 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor23, fibre_anchor20, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_21 : G (23 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor23, fibre_anchor21, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_22 : G (23 : Fin 24) (22 : Fin 24) = 1 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_entry23_23 : G (23 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [G, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor23, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem G_row23 (c : Fin 24) : G 23 c = if c = 8 then -1 else if c = 22 then 1 else 0 := by
  fin_cases c
  · change G 23 (0 : Fin 24) = 0
    exact G_entry23_0
  · change G 23 (1 : Fin 24) = 0
    exact G_entry23_1
  · change G 23 (2 : Fin 24) = 0
    exact G_entry23_2
  · change G 23 (3 : Fin 24) = 0
    exact G_entry23_3
  · change G 23 (4 : Fin 24) = 0
    exact G_entry23_4
  · change G 23 (5 : Fin 24) = 0
    exact G_entry23_5
  · change G 23 (6 : Fin 24) = 0
    exact G_entry23_6
  · change G 23 (7 : Fin 24) = 0
    exact G_entry23_7
  · change G 23 (8 : Fin 24) = -1
    exact G_entry23_8
  · change G 23 (9 : Fin 24) = 0
    exact G_entry23_9
  · change G 23 (10 : Fin 24) = 0
    exact G_entry23_10
  · change G 23 (11 : Fin 24) = 0
    exact G_entry23_11
  · change G 23 (12 : Fin 24) = 0
    exact G_entry23_12
  · change G 23 (13 : Fin 24) = 0
    exact G_entry23_13
  · change G 23 (14 : Fin 24) = 0
    exact G_entry23_14
  · change G 23 (15 : Fin 24) = 0
    exact G_entry23_15
  · change G 23 (16 : Fin 24) = 0
    exact G_entry23_16
  · change G 23 (17 : Fin 24) = 0
    exact G_entry23_17
  · change G 23 (18 : Fin 24) = 0
    exact G_entry23_18
  · change G 23 (19 : Fin 24) = 0
    exact G_entry23_19
  · change G 23 (20 : Fin 24) = 0
    exact G_entry23_20
  · change G 23 (21 : Fin 24) = 0
    exact G_entry23_21
  · change G 23 (22 : Fin 24) = 1
    exact G_entry23_22
  · change G 23 (23 : Fin 24) = 0
    exact G_entry23_23
theorem L_entry22_0 : L (22 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor22, fibre_anchor0, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_1 : L (22 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor22, fibre_anchor1, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_2 : L (22 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor22, fibre_anchor2, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_3 : L (22 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor22, fibre_anchor3, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_4 : L (22 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor22, fibre_anchor4, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_5 : L (22 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor22, fibre_anchor5, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_6 : L (22 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_7 : L (22 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_8 : L (22 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor22, fibre_anchor8, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_9 : L (22 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor22, fibre_anchor9, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_10 : L (22 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor22, fibre_anchor10, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_11 : L (22 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor22, fibre_anchor11, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_12 : L (22 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor22, fibre_anchor12, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_13 : L (22 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor22, fibre_anchor13, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_14 : L (22 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor22, fibre_anchor14, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_15 : L (22 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor22, fibre_anchor15, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_16 : L (22 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor22, fibre_anchor16, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_17 : L (22 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor22, fibre_anchor17, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_18 : L (22 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor22, fibre_anchor18, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_19 : L (22 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor22, fibre_anchor19, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_20 : L (22 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor22, fibre_anchor20, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_21 : L (22 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor22, fibre_anchor21, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_22 : L (22 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry22_23 : L (22 : Fin 24) (23 : Fin 24) = -1 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_row22 (c : Fin 24) : L 22 c = if c = 23 then -1 else 0 := by
  fin_cases c
  · change L 22 (0 : Fin 24) = 0
    exact L_entry22_0
  · change L 22 (1 : Fin 24) = 0
    exact L_entry22_1
  · change L 22 (2 : Fin 24) = 0
    exact L_entry22_2
  · change L 22 (3 : Fin 24) = 0
    exact L_entry22_3
  · change L 22 (4 : Fin 24) = 0
    exact L_entry22_4
  · change L 22 (5 : Fin 24) = 0
    exact L_entry22_5
  · change L 22 (6 : Fin 24) = 0
    exact L_entry22_6
  · change L 22 (7 : Fin 24) = 0
    exact L_entry22_7
  · change L 22 (8 : Fin 24) = 0
    exact L_entry22_8
  · change L 22 (9 : Fin 24) = 0
    exact L_entry22_9
  · change L 22 (10 : Fin 24) = 0
    exact L_entry22_10
  · change L 22 (11 : Fin 24) = 0
    exact L_entry22_11
  · change L 22 (12 : Fin 24) = 0
    exact L_entry22_12
  · change L 22 (13 : Fin 24) = 0
    exact L_entry22_13
  · change L 22 (14 : Fin 24) = 0
    exact L_entry22_14
  · change L 22 (15 : Fin 24) = 0
    exact L_entry22_15
  · change L 22 (16 : Fin 24) = 0
    exact L_entry22_16
  · change L 22 (17 : Fin 24) = 0
    exact L_entry22_17
  · change L 22 (18 : Fin 24) = 0
    exact L_entry22_18
  · change L 22 (19 : Fin 24) = 0
    exact L_entry22_19
  · change L 22 (20 : Fin 24) = 0
    exact L_entry22_20
  · change L 22 (21 : Fin 24) = 0
    exact L_entry22_21
  · change L 22 (22 : Fin 24) = 0
    exact L_entry22_22
  · change L 22 (23 : Fin 24) = -1
    exact L_entry22_23
theorem L_entry23_0 : L (23 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor23, fibre_anchor0, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_1 : L (23 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor23, fibre_anchor1, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_2 : L (23 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor23, fibre_anchor2, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_3 : L (23 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor23, fibre_anchor3, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_4 : L (23 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor23, fibre_anchor4, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_5 : L (23 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor23, fibre_anchor5, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_6 : L (23 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_7 : L (23 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_8 : L (23 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor23, fibre_anchor8, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_9 : L (23 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor23, fibre_anchor9, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_10 : L (23 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor23, fibre_anchor10, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_11 : L (23 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor23, fibre_anchor11, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_12 : L (23 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor23, fibre_anchor12, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_13 : L (23 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor23, fibre_anchor13, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_14 : L (23 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor23, fibre_anchor14, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_15 : L (23 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor23, fibre_anchor15, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_16 : L (23 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor23, fibre_anchor16, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_17 : L (23 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor23, fibre_anchor17, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_18 : L (23 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor23, fibre_anchor18, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_19 : L (23 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor23, fibre_anchor19, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_20 : L (23 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor23, fibre_anchor20, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_21 : L (23 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor23, fibre_anchor21, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_22 : L (23 : Fin 24) (22 : Fin 24) = 1 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_entry23_23 : L (23 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor23, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem L_row23 (c : Fin 24) : L 23 c = if c = 22 then 1 else 0 := by
  fin_cases c
  · change L 23 (0 : Fin 24) = 0
    exact L_entry23_0
  · change L 23 (1 : Fin 24) = 0
    exact L_entry23_1
  · change L 23 (2 : Fin 24) = 0
    exact L_entry23_2
  · change L 23 (3 : Fin 24) = 0
    exact L_entry23_3
  · change L 23 (4 : Fin 24) = 0
    exact L_entry23_4
  · change L 23 (5 : Fin 24) = 0
    exact L_entry23_5
  · change L 23 (6 : Fin 24) = 0
    exact L_entry23_6
  · change L 23 (7 : Fin 24) = 0
    exact L_entry23_7
  · change L 23 (8 : Fin 24) = 0
    exact L_entry23_8
  · change L 23 (9 : Fin 24) = 0
    exact L_entry23_9
  · change L 23 (10 : Fin 24) = 0
    exact L_entry23_10
  · change L 23 (11 : Fin 24) = 0
    exact L_entry23_11
  · change L 23 (12 : Fin 24) = 0
    exact L_entry23_12
  · change L 23 (13 : Fin 24) = 0
    exact L_entry23_13
  · change L 23 (14 : Fin 24) = 0
    exact L_entry23_14
  · change L 23 (15 : Fin 24) = 0
    exact L_entry23_15
  · change L 23 (16 : Fin 24) = 0
    exact L_entry23_16
  · change L 23 (17 : Fin 24) = 0
    exact L_entry23_17
  · change L 23 (18 : Fin 24) = 0
    exact L_entry23_18
  · change L 23 (19 : Fin 24) = 0
    exact L_entry23_19
  · change L 23 (20 : Fin 24) = 0
    exact L_entry23_20
  · change L 23 (21 : Fin 24) = 0
    exact L_entry23_21
  · change L 23 (22 : Fin 24) = 1
    exact L_entry23_22
  · change L 23 (23 : Fin 24) = 0
    exact L_entry23_23
theorem GG_entry22_0 : GG (22 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor22, fibre_anchor0, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_1 : GG (22 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor22, fibre_anchor1, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_2 : GG (22 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor22, fibre_anchor2, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_3 : GG (22 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor22, fibre_anchor3, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_4 : GG (22 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor22, fibre_anchor4, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_5 : GG (22 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor22, fibre_anchor5, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_6 : GG (22 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_7 : GG (22 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_8 : GG (22 : Fin 24) (8 : Fin 24) = 2 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor22, fibre_anchor8, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_9 : GG (22 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor22, fibre_anchor9, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_10 : GG (22 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor22, fibre_anchor10, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_11 : GG (22 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor22, fibre_anchor11, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_12 : GG (22 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor22, fibre_anchor12, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_13 : GG (22 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor22, fibre_anchor13, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_14 : GG (22 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor22, fibre_anchor14, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_15 : GG (22 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor22, fibre_anchor15, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_16 : GG (22 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor22, fibre_anchor16, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_17 : GG (22 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor22, fibre_anchor17, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_18 : GG (22 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor22, fibre_anchor18, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_19 : GG (22 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor22, fibre_anchor19, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_20 : GG (22 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor22, fibre_anchor20, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_21 : GG (22 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor22, fibre_anchor21, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_22 : GG (22 : Fin 24) (22 : Fin 24) = -2 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry22_23 : GG (22 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_row22 (c : Fin 24) : GG 22 c = if c = 8 then 2 else if c = 22 then -2 else 0 := by
  fin_cases c
  · change GG 22 (0 : Fin 24) = 0
    exact GG_entry22_0
  · change GG 22 (1 : Fin 24) = 0
    exact GG_entry22_1
  · change GG 22 (2 : Fin 24) = 0
    exact GG_entry22_2
  · change GG 22 (3 : Fin 24) = 0
    exact GG_entry22_3
  · change GG 22 (4 : Fin 24) = 0
    exact GG_entry22_4
  · change GG 22 (5 : Fin 24) = 0
    exact GG_entry22_5
  · change GG 22 (6 : Fin 24) = 0
    exact GG_entry22_6
  · change GG 22 (7 : Fin 24) = 0
    exact GG_entry22_7
  · change GG 22 (8 : Fin 24) = 2
    exact GG_entry22_8
  · change GG 22 (9 : Fin 24) = 0
    exact GG_entry22_9
  · change GG 22 (10 : Fin 24) = 0
    exact GG_entry22_10
  · change GG 22 (11 : Fin 24) = 0
    exact GG_entry22_11
  · change GG 22 (12 : Fin 24) = 0
    exact GG_entry22_12
  · change GG 22 (13 : Fin 24) = 0
    exact GG_entry22_13
  · change GG 22 (14 : Fin 24) = 0
    exact GG_entry22_14
  · change GG 22 (15 : Fin 24) = 0
    exact GG_entry22_15
  · change GG 22 (16 : Fin 24) = 0
    exact GG_entry22_16
  · change GG 22 (17 : Fin 24) = 0
    exact GG_entry22_17
  · change GG 22 (18 : Fin 24) = 0
    exact GG_entry22_18
  · change GG 22 (19 : Fin 24) = 0
    exact GG_entry22_19
  · change GG 22 (20 : Fin 24) = 0
    exact GG_entry22_20
  · change GG 22 (21 : Fin 24) = 0
    exact GG_entry22_21
  · change GG 22 (22 : Fin 24) = -2
    exact GG_entry22_22
  · change GG 22 (23 : Fin 24) = 0
    exact GG_entry22_23
theorem GG_entry23_0 : GG (23 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor23, fibre_anchor0, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_1 : GG (23 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor23, fibre_anchor1, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_2 : GG (23 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor23, fibre_anchor2, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_3 : GG (23 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor23, fibre_anchor3, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_4 : GG (23 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor23, fibre_anchor4, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_5 : GG (23 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor23, fibre_anchor5, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_6 : GG (23 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_7 : GG (23 : Fin 24) (7 : Fin 24) = -2 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_8 : GG (23 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor23, fibre_anchor8, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_9 : GG (23 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor23, fibre_anchor9, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_10 : GG (23 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor23, fibre_anchor10, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_11 : GG (23 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor23, fibre_anchor11, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_12 : GG (23 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor23, fibre_anchor12, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_13 : GG (23 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor23, fibre_anchor13, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_14 : GG (23 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor23, fibre_anchor14, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_15 : GG (23 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor23, fibre_anchor15, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_16 : GG (23 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor23, fibre_anchor16, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_17 : GG (23 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor23, fibre_anchor17, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_18 : GG (23 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor23, fibre_anchor18, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_19 : GG (23 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor23, fibre_anchor19, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_20 : GG (23 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor23, fibre_anchor20, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_21 : GG (23 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor23, fibre_anchor21, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_22 : GG (23 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_entry23_23 : GG (23 : Fin 24) (23 : Fin 24) = -2 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor23, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_succ]
  <;> norm_num
theorem GG_row23 (c : Fin 24) : GG 23 c = if c = 7 then -2 else if c = 23 then -2 else 0 := by
  fin_cases c
  · change GG 23 (0 : Fin 24) = 0
    exact GG_entry23_0
  · change GG 23 (1 : Fin 24) = 0
    exact GG_entry23_1
  · change GG 23 (2 : Fin 24) = 0
    exact GG_entry23_2
  · change GG 23 (3 : Fin 24) = 0
    exact GG_entry23_3
  · change GG 23 (4 : Fin 24) = 0
    exact GG_entry23_4
  · change GG 23 (5 : Fin 24) = 0
    exact GG_entry23_5
  · change GG 23 (6 : Fin 24) = 0
    exact GG_entry23_6
  · change GG 23 (7 : Fin 24) = -2
    exact GG_entry23_7
  · change GG 23 (8 : Fin 24) = 0
    exact GG_entry23_8
  · change GG 23 (9 : Fin 24) = 0
    exact GG_entry23_9
  · change GG 23 (10 : Fin 24) = 0
    exact GG_entry23_10
  · change GG 23 (11 : Fin 24) = 0
    exact GG_entry23_11
  · change GG 23 (12 : Fin 24) = 0
    exact GG_entry23_12
  · change GG 23 (13 : Fin 24) = 0
    exact GG_entry23_13
  · change GG 23 (14 : Fin 24) = 0
    exact GG_entry23_14
  · change GG 23 (15 : Fin 24) = 0
    exact GG_entry23_15
  · change GG 23 (16 : Fin 24) = 0
    exact GG_entry23_16
  · change GG 23 (17 : Fin 24) = 0
    exact GG_entry23_17
  · change GG 23 (18 : Fin 24) = 0
    exact GG_entry23_18
  · change GG 23 (19 : Fin 24) = 0
    exact GG_entry23_19
  · change GG 23 (20 : Fin 24) = 0
    exact GG_entry23_20
  · change GG 23 (21 : Fin 24) = 0
    exact GG_entry23_21
  · change GG 23 (22 : Fin 24) = 0
    exact GG_entry23_22
  · change GG 23 (23 : Fin 24) = -2
    exact GG_entry23_23
theorem GL_entry22_0 : GL (22 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor22, fibre_anchor0, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_1 : GL (22 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor22, fibre_anchor1, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_2 : GL (22 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor22, fibre_anchor2, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_3 : GL (22 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor22, fibre_anchor3, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_4 : GL (22 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor22, fibre_anchor4, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_5 : GL (22 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor22, fibre_anchor5, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_6 : GL (22 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_7 : GL (22 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_8 : GL (22 : Fin 24) (8 : Fin 24) = 1 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor22, fibre_anchor8, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_9 : GL (22 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor22, fibre_anchor9, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_10 : GL (22 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor22, fibre_anchor10, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_11 : GL (22 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor22, fibre_anchor11, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_12 : GL (22 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor22, fibre_anchor12, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_13 : GL (22 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor22, fibre_anchor13, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_14 : GL (22 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor22, fibre_anchor14, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_15 : GL (22 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor22, fibre_anchor15, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_16 : GL (22 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor22, fibre_anchor16, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_17 : GL (22 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor22, fibre_anchor17, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_18 : GL (22 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor22, fibre_anchor18, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_19 : GL (22 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor22, fibre_anchor19, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_20 : GL (22 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor22, fibre_anchor20, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_21 : GL (22 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor22, fibre_anchor21, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_22 : GL (22 : Fin 24) (22 : Fin 24) = -1 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry22_23 : GL (22 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_row22 (c : Fin 24) : GL 22 c = if c = 8 then 1 else if c = 22 then -1 else 0 := by
  fin_cases c
  · change GL 22 (0 : Fin 24) = 0
    exact GL_entry22_0
  · change GL 22 (1 : Fin 24) = 0
    exact GL_entry22_1
  · change GL 22 (2 : Fin 24) = 0
    exact GL_entry22_2
  · change GL 22 (3 : Fin 24) = 0
    exact GL_entry22_3
  · change GL 22 (4 : Fin 24) = 0
    exact GL_entry22_4
  · change GL 22 (5 : Fin 24) = 0
    exact GL_entry22_5
  · change GL 22 (6 : Fin 24) = 0
    exact GL_entry22_6
  · change GL 22 (7 : Fin 24) = 0
    exact GL_entry22_7
  · change GL 22 (8 : Fin 24) = 1
    exact GL_entry22_8
  · change GL 22 (9 : Fin 24) = 0
    exact GL_entry22_9
  · change GL 22 (10 : Fin 24) = 0
    exact GL_entry22_10
  · change GL 22 (11 : Fin 24) = 0
    exact GL_entry22_11
  · change GL 22 (12 : Fin 24) = 0
    exact GL_entry22_12
  · change GL 22 (13 : Fin 24) = 0
    exact GL_entry22_13
  · change GL 22 (14 : Fin 24) = 0
    exact GL_entry22_14
  · change GL 22 (15 : Fin 24) = 0
    exact GL_entry22_15
  · change GL 22 (16 : Fin 24) = 0
    exact GL_entry22_16
  · change GL 22 (17 : Fin 24) = 0
    exact GL_entry22_17
  · change GL 22 (18 : Fin 24) = 0
    exact GL_entry22_18
  · change GL 22 (19 : Fin 24) = 0
    exact GL_entry22_19
  · change GL 22 (20 : Fin 24) = 0
    exact GL_entry22_20
  · change GL 22 (21 : Fin 24) = 0
    exact GL_entry22_21
  · change GL 22 (22 : Fin 24) = -1
    exact GL_entry22_22
  · change GL 22 (23 : Fin 24) = 0
    exact GL_entry22_23
theorem GL_entry23_0 : GL (23 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor23, fibre_anchor0, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_1 : GL (23 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor23, fibre_anchor1, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_2 : GL (23 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor23, fibre_anchor2, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_3 : GL (23 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor23, fibre_anchor3, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_4 : GL (23 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor23, fibre_anchor4, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_5 : GL (23 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor23, fibre_anchor5, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_6 : GL (23 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_7 : GL (23 : Fin 24) (7 : Fin 24) = -1 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_8 : GL (23 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor23, fibre_anchor8, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_9 : GL (23 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor23, fibre_anchor9, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_10 : GL (23 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor23, fibre_anchor10, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_11 : GL (23 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor23, fibre_anchor11, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_12 : GL (23 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor23, fibre_anchor12, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_13 : GL (23 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor23, fibre_anchor13, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_14 : GL (23 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor23, fibre_anchor14, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_15 : GL (23 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor23, fibre_anchor15, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_16 : GL (23 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor23, fibre_anchor16, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_17 : GL (23 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor23, fibre_anchor17, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_18 : GL (23 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor23, fibre_anchor18, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_19 : GL (23 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor23, fibre_anchor19, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_20 : GL (23 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor23, fibre_anchor20, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_21 : GL (23 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor23, fibre_anchor21, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_22 : GL (23 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_entry23_23 : GL (23 : Fin 24) (23 : Fin 24) = -1 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor23, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem GL_row23 (c : Fin 24) : GL 23 c = if c = 7 then -1 else if c = 23 then -1 else 0 := by
  fin_cases c
  · change GL 23 (0 : Fin 24) = 0
    exact GL_entry23_0
  · change GL 23 (1 : Fin 24) = 0
    exact GL_entry23_1
  · change GL 23 (2 : Fin 24) = 0
    exact GL_entry23_2
  · change GL 23 (3 : Fin 24) = 0
    exact GL_entry23_3
  · change GL 23 (4 : Fin 24) = 0
    exact GL_entry23_4
  · change GL 23 (5 : Fin 24) = 0
    exact GL_entry23_5
  · change GL 23 (6 : Fin 24) = 0
    exact GL_entry23_6
  · change GL 23 (7 : Fin 24) = -1
    exact GL_entry23_7
  · change GL 23 (8 : Fin 24) = 0
    exact GL_entry23_8
  · change GL 23 (9 : Fin 24) = 0
    exact GL_entry23_9
  · change GL 23 (10 : Fin 24) = 0
    exact GL_entry23_10
  · change GL 23 (11 : Fin 24) = 0
    exact GL_entry23_11
  · change GL 23 (12 : Fin 24) = 0
    exact GL_entry23_12
  · change GL 23 (13 : Fin 24) = 0
    exact GL_entry23_13
  · change GL 23 (14 : Fin 24) = 0
    exact GL_entry23_14
  · change GL 23 (15 : Fin 24) = 0
    exact GL_entry23_15
  · change GL 23 (16 : Fin 24) = 0
    exact GL_entry23_16
  · change GL 23 (17 : Fin 24) = 0
    exact GL_entry23_17
  · change GL 23 (18 : Fin 24) = 0
    exact GL_entry23_18
  · change GL 23 (19 : Fin 24) = 0
    exact GL_entry23_19
  · change GL 23 (20 : Fin 24) = 0
    exact GL_entry23_20
  · change GL 23 (21 : Fin 24) = 0
    exact GL_entry23_21
  · change GL 23 (22 : Fin 24) = 0
    exact GL_entry23_22
  · change GL 23 (23 : Fin 24) = -1
    exact GL_entry23_23
theorem LL_entry22_0 : LL (22 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor22, fibre_anchor0, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_1 : LL (22 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor22, fibre_anchor1, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_2 : LL (22 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor22, fibre_anchor2, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_3 : LL (22 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor22, fibre_anchor3, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_4 : LL (22 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor22, fibre_anchor4, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_5 : LL (22 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor22, fibre_anchor5, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_6 : LL (22 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_7 : LL (22 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_8 : LL (22 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor22, fibre_anchor8, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_9 : LL (22 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor22, fibre_anchor9, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_10 : LL (22 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor22, fibre_anchor10, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_11 : LL (22 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor22, fibre_anchor11, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_12 : LL (22 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor22, fibre_anchor12, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_13 : LL (22 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor22, fibre_anchor13, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_14 : LL (22 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor22, fibre_anchor14, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_15 : LL (22 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor22, fibre_anchor15, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_16 : LL (22 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor22, fibre_anchor16, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_17 : LL (22 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor22, fibre_anchor17, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_18 : LL (22 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor22, fibre_anchor18, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_19 : LL (22 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor22, fibre_anchor19, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_20 : LL (22 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor22, fibre_anchor20, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_21 : LL (22 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor22, fibre_anchor21, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_22 : LL (22 : Fin 24) (22 : Fin 24) = -1 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry22_23 : LL (22 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_row22 (c : Fin 24) : LL 22 c = if c = 22 then -1 else 0 := by
  fin_cases c
  · change LL 22 (0 : Fin 24) = 0
    exact LL_entry22_0
  · change LL 22 (1 : Fin 24) = 0
    exact LL_entry22_1
  · change LL 22 (2 : Fin 24) = 0
    exact LL_entry22_2
  · change LL 22 (3 : Fin 24) = 0
    exact LL_entry22_3
  · change LL 22 (4 : Fin 24) = 0
    exact LL_entry22_4
  · change LL 22 (5 : Fin 24) = 0
    exact LL_entry22_5
  · change LL 22 (6 : Fin 24) = 0
    exact LL_entry22_6
  · change LL 22 (7 : Fin 24) = 0
    exact LL_entry22_7
  · change LL 22 (8 : Fin 24) = 0
    exact LL_entry22_8
  · change LL 22 (9 : Fin 24) = 0
    exact LL_entry22_9
  · change LL 22 (10 : Fin 24) = 0
    exact LL_entry22_10
  · change LL 22 (11 : Fin 24) = 0
    exact LL_entry22_11
  · change LL 22 (12 : Fin 24) = 0
    exact LL_entry22_12
  · change LL 22 (13 : Fin 24) = 0
    exact LL_entry22_13
  · change LL 22 (14 : Fin 24) = 0
    exact LL_entry22_14
  · change LL 22 (15 : Fin 24) = 0
    exact LL_entry22_15
  · change LL 22 (16 : Fin 24) = 0
    exact LL_entry22_16
  · change LL 22 (17 : Fin 24) = 0
    exact LL_entry22_17
  · change LL 22 (18 : Fin 24) = 0
    exact LL_entry22_18
  · change LL 22 (19 : Fin 24) = 0
    exact LL_entry22_19
  · change LL 22 (20 : Fin 24) = 0
    exact LL_entry22_20
  · change LL 22 (21 : Fin 24) = 0
    exact LL_entry22_21
  · change LL 22 (22 : Fin 24) = -1
    exact LL_entry22_22
  · change LL 22 (23 : Fin 24) = 0
    exact LL_entry22_23
theorem LL_entry23_0 : LL (23 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor23, fibre_anchor0, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_1 : LL (23 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor23, fibre_anchor1, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_2 : LL (23 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor23, fibre_anchor2, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_3 : LL (23 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor23, fibre_anchor3, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_4 : LL (23 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor23, fibre_anchor4, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_5 : LL (23 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor23, fibre_anchor5, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_6 : LL (23 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_7 : LL (23 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_8 : LL (23 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor23, fibre_anchor8, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_9 : LL (23 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor23, fibre_anchor9, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_10 : LL (23 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor23, fibre_anchor10, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_11 : LL (23 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor23, fibre_anchor11, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_12 : LL (23 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor23, fibre_anchor12, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_13 : LL (23 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor23, fibre_anchor13, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_14 : LL (23 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor23, fibre_anchor14, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_15 : LL (23 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor23, fibre_anchor15, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_16 : LL (23 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor23, fibre_anchor16, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_17 : LL (23 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor23, fibre_anchor17, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_18 : LL (23 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor23, fibre_anchor18, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_19 : LL (23 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor23, fibre_anchor19, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_20 : LL (23 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor23, fibre_anchor20, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_21 : LL (23 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor23, fibre_anchor21, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_22 : LL (23 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_entry23_23 : LL (23 : Fin 24) (23 : Fin 24) = -1 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor23, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem LL_row23 (c : Fin 24) : LL 23 c = if c = 23 then -1 else 0 := by
  fin_cases c
  · change LL 23 (0 : Fin 24) = 0
    exact LL_entry23_0
  · change LL 23 (1 : Fin 24) = 0
    exact LL_entry23_1
  · change LL 23 (2 : Fin 24) = 0
    exact LL_entry23_2
  · change LL 23 (3 : Fin 24) = 0
    exact LL_entry23_3
  · change LL 23 (4 : Fin 24) = 0
    exact LL_entry23_4
  · change LL 23 (5 : Fin 24) = 0
    exact LL_entry23_5
  · change LL 23 (6 : Fin 24) = 0
    exact LL_entry23_6
  · change LL 23 (7 : Fin 24) = 0
    exact LL_entry23_7
  · change LL 23 (8 : Fin 24) = 0
    exact LL_entry23_8
  · change LL 23 (9 : Fin 24) = 0
    exact LL_entry23_9
  · change LL 23 (10 : Fin 24) = 0
    exact LL_entry23_10
  · change LL 23 (11 : Fin 24) = 0
    exact LL_entry23_11
  · change LL 23 (12 : Fin 24) = 0
    exact LL_entry23_12
  · change LL 23 (13 : Fin 24) = 0
    exact LL_entry23_13
  · change LL 23 (14 : Fin 24) = 0
    exact LL_entry23_14
  · change LL 23 (15 : Fin 24) = 0
    exact LL_entry23_15
  · change LL 23 (16 : Fin 24) = 0
    exact LL_entry23_16
  · change LL 23 (17 : Fin 24) = 0
    exact LL_entry23_17
  · change LL 23 (18 : Fin 24) = 0
    exact LL_entry23_18
  · change LL 23 (19 : Fin 24) = 0
    exact LL_entry23_19
  · change LL 23 (20 : Fin 24) = 0
    exact LL_entry23_20
  · change LL 23 (21 : Fin 24) = 0
    exact LL_entry23_21
  · change LL 23 (22 : Fin 24) = 0
    exact LL_entry23_22
  · change LL 23 (23 : Fin 24) = -1
    exact LL_entry23_23
theorem C4_entry22_0 : C4 (22 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor22, fibre_anchor0, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_1 : C4 (22 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor22, fibre_anchor1, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_2 : C4 (22 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor22, fibre_anchor2, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_3 : C4 (22 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor22, fibre_anchor3, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_4 : C4 (22 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor22, fibre_anchor4, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_5 : C4 (22 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor22, fibre_anchor5, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_6 : C4 (22 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_7 : C4 (22 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_8 : C4 (22 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor22, fibre_anchor8, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_9 : C4 (22 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor22, fibre_anchor9, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_10 : C4 (22 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor22, fibre_anchor10, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_11 : C4 (22 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor22, fibre_anchor11, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_12 : C4 (22 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor22, fibre_anchor12, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_13 : C4 (22 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor22, fibre_anchor13, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_14 : C4 (22 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor22, fibre_anchor14, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_15 : C4 (22 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor22, fibre_anchor15, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_16 : C4 (22 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor22, fibre_anchor16, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_17 : C4 (22 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor22, fibre_anchor17, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_18 : C4 (22 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor22, fibre_anchor18, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_19 : C4 (22 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor22, fibre_anchor19, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_20 : C4 (22 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor22, fibre_anchor20, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_21 : C4 (22 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor22, fibre_anchor21, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_22 : C4 (22 : Fin 24) (22 : Fin 24) = 2 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry22_23 : C4 (22 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_row22 (c : Fin 24) : C4 22 c = if c = 22 then 2 else 0 := by
  fin_cases c
  · change C4 22 (0 : Fin 24) = 0
    exact C4_entry22_0
  · change C4 22 (1 : Fin 24) = 0
    exact C4_entry22_1
  · change C4 22 (2 : Fin 24) = 0
    exact C4_entry22_2
  · change C4 22 (3 : Fin 24) = 0
    exact C4_entry22_3
  · change C4 22 (4 : Fin 24) = 0
    exact C4_entry22_4
  · change C4 22 (5 : Fin 24) = 0
    exact C4_entry22_5
  · change C4 22 (6 : Fin 24) = 0
    exact C4_entry22_6
  · change C4 22 (7 : Fin 24) = 0
    exact C4_entry22_7
  · change C4 22 (8 : Fin 24) = 0
    exact C4_entry22_8
  · change C4 22 (9 : Fin 24) = 0
    exact C4_entry22_9
  · change C4 22 (10 : Fin 24) = 0
    exact C4_entry22_10
  · change C4 22 (11 : Fin 24) = 0
    exact C4_entry22_11
  · change C4 22 (12 : Fin 24) = 0
    exact C4_entry22_12
  · change C4 22 (13 : Fin 24) = 0
    exact C4_entry22_13
  · change C4 22 (14 : Fin 24) = 0
    exact C4_entry22_14
  · change C4 22 (15 : Fin 24) = 0
    exact C4_entry22_15
  · change C4 22 (16 : Fin 24) = 0
    exact C4_entry22_16
  · change C4 22 (17 : Fin 24) = 0
    exact C4_entry22_17
  · change C4 22 (18 : Fin 24) = 0
    exact C4_entry22_18
  · change C4 22 (19 : Fin 24) = 0
    exact C4_entry22_19
  · change C4 22 (20 : Fin 24) = 0
    exact C4_entry22_20
  · change C4 22 (21 : Fin 24) = 0
    exact C4_entry22_21
  · change C4 22 (22 : Fin 24) = 2
    exact C4_entry22_22
  · change C4 22 (23 : Fin 24) = 0
    exact C4_entry22_23
theorem C4_entry23_0 : C4 (23 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor23, fibre_anchor0, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_1 : C4 (23 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor23, fibre_anchor1, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_2 : C4 (23 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor23, fibre_anchor2, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_3 : C4 (23 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor23, fibre_anchor3, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_4 : C4 (23 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor23, fibre_anchor4, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_5 : C4 (23 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor23, fibre_anchor5, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_6 : C4 (23 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_7 : C4 (23 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_8 : C4 (23 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor23, fibre_anchor8, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_9 : C4 (23 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor23, fibre_anchor9, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_10 : C4 (23 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor23, fibre_anchor10, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_11 : C4 (23 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor23, fibre_anchor11, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_12 : C4 (23 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor23, fibre_anchor12, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_13 : C4 (23 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor23, fibre_anchor13, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_14 : C4 (23 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor23, fibre_anchor14, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_15 : C4 (23 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor23, fibre_anchor15, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_16 : C4 (23 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor23, fibre_anchor16, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_17 : C4 (23 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor23, fibre_anchor17, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_18 : C4 (23 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor23, fibre_anchor18, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_19 : C4 (23 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor23, fibre_anchor19, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_20 : C4 (23 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor23, fibre_anchor20, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_21 : C4 (23 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor23, fibre_anchor21, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_22 : C4 (23 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_entry23_23 : C4 (23 : Fin 24) (23 : Fin 24) = 2 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor23, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C4_row23 (c : Fin 24) : C4 23 c = if c = 23 then 2 else 0 := by
  fin_cases c
  · change C4 23 (0 : Fin 24) = 0
    exact C4_entry23_0
  · change C4 23 (1 : Fin 24) = 0
    exact C4_entry23_1
  · change C4 23 (2 : Fin 24) = 0
    exact C4_entry23_2
  · change C4 23 (3 : Fin 24) = 0
    exact C4_entry23_3
  · change C4 23 (4 : Fin 24) = 0
    exact C4_entry23_4
  · change C4 23 (5 : Fin 24) = 0
    exact C4_entry23_5
  · change C4 23 (6 : Fin 24) = 0
    exact C4_entry23_6
  · change C4 23 (7 : Fin 24) = 0
    exact C4_entry23_7
  · change C4 23 (8 : Fin 24) = 0
    exact C4_entry23_8
  · change C4 23 (9 : Fin 24) = 0
    exact C4_entry23_9
  · change C4 23 (10 : Fin 24) = 0
    exact C4_entry23_10
  · change C4 23 (11 : Fin 24) = 0
    exact C4_entry23_11
  · change C4 23 (12 : Fin 24) = 0
    exact C4_entry23_12
  · change C4 23 (13 : Fin 24) = 0
    exact C4_entry23_13
  · change C4 23 (14 : Fin 24) = 0
    exact C4_entry23_14
  · change C4 23 (15 : Fin 24) = 0
    exact C4_entry23_15
  · change C4 23 (16 : Fin 24) = 0
    exact C4_entry23_16
  · change C4 23 (17 : Fin 24) = 0
    exact C4_entry23_17
  · change C4 23 (18 : Fin 24) = 0
    exact C4_entry23_18
  · change C4 23 (19 : Fin 24) = 0
    exact C4_entry23_19
  · change C4 23 (20 : Fin 24) = 0
    exact C4_entry23_20
  · change C4 23 (21 : Fin 24) = 0
    exact C4_entry23_21
  · change C4 23 (22 : Fin 24) = 0
    exact C4_entry23_22
  · change C4 23 (23 : Fin 24) = 2
    exact C4_entry23_23
theorem C2_entry22_0 : C2 (22 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor22, fibre_anchor0, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_1 : C2 (22 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor22, fibre_anchor1, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_2 : C2 (22 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor22, fibre_anchor2, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_3 : C2 (22 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor22, fibre_anchor3, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_4 : C2 (22 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor22, fibre_anchor4, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_5 : C2 (22 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor22, fibre_anchor5, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_6 : C2 (22 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_7 : C2 (22 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_8 : C2 (22 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor22, fibre_anchor8, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_9 : C2 (22 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor22, fibre_anchor9, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_10 : C2 (22 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor22, fibre_anchor10, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_11 : C2 (22 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor22, fibre_anchor11, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_12 : C2 (22 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor22, fibre_anchor12, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_13 : C2 (22 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor22, fibre_anchor13, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_14 : C2 (22 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor22, fibre_anchor14, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_15 : C2 (22 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor22, fibre_anchor15, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_16 : C2 (22 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor22, fibre_anchor16, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_17 : C2 (22 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor22, fibre_anchor17, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_18 : C2 (22 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor22, fibre_anchor18, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_19 : C2 (22 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor22, fibre_anchor19, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_20 : C2 (22 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor22, fibre_anchor20, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_21 : C2 (22 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor22, fibre_anchor21, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_22 : C2 (22 : Fin 24) (22 : Fin 24) = 8 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry22_23 : C2 (22 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_row22 (c : Fin 24) : C2 22 c = if c = 22 then 8 else 0 := by
  fin_cases c
  · change C2 22 (0 : Fin 24) = 0
    exact C2_entry22_0
  · change C2 22 (1 : Fin 24) = 0
    exact C2_entry22_1
  · change C2 22 (2 : Fin 24) = 0
    exact C2_entry22_2
  · change C2 22 (3 : Fin 24) = 0
    exact C2_entry22_3
  · change C2 22 (4 : Fin 24) = 0
    exact C2_entry22_4
  · change C2 22 (5 : Fin 24) = 0
    exact C2_entry22_5
  · change C2 22 (6 : Fin 24) = 0
    exact C2_entry22_6
  · change C2 22 (7 : Fin 24) = 0
    exact C2_entry22_7
  · change C2 22 (8 : Fin 24) = 0
    exact C2_entry22_8
  · change C2 22 (9 : Fin 24) = 0
    exact C2_entry22_9
  · change C2 22 (10 : Fin 24) = 0
    exact C2_entry22_10
  · change C2 22 (11 : Fin 24) = 0
    exact C2_entry22_11
  · change C2 22 (12 : Fin 24) = 0
    exact C2_entry22_12
  · change C2 22 (13 : Fin 24) = 0
    exact C2_entry22_13
  · change C2 22 (14 : Fin 24) = 0
    exact C2_entry22_14
  · change C2 22 (15 : Fin 24) = 0
    exact C2_entry22_15
  · change C2 22 (16 : Fin 24) = 0
    exact C2_entry22_16
  · change C2 22 (17 : Fin 24) = 0
    exact C2_entry22_17
  · change C2 22 (18 : Fin 24) = 0
    exact C2_entry22_18
  · change C2 22 (19 : Fin 24) = 0
    exact C2_entry22_19
  · change C2 22 (20 : Fin 24) = 0
    exact C2_entry22_20
  · change C2 22 (21 : Fin 24) = 0
    exact C2_entry22_21
  · change C2 22 (22 : Fin 24) = 8
    exact C2_entry22_22
  · change C2 22 (23 : Fin 24) = 0
    exact C2_entry22_23
theorem C2_entry23_0 : C2 (23 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor23, fibre_anchor0, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_1 : C2 (23 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor23, fibre_anchor1, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_2 : C2 (23 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor23, fibre_anchor2, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_3 : C2 (23 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor23, fibre_anchor3, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_4 : C2 (23 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor23, fibre_anchor4, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_5 : C2 (23 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor23, fibre_anchor5, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_6 : C2 (23 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_7 : C2 (23 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_8 : C2 (23 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor23, fibre_anchor8, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_9 : C2 (23 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor23, fibre_anchor9, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_10 : C2 (23 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor23, fibre_anchor10, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_11 : C2 (23 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor23, fibre_anchor11, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_12 : C2 (23 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor23, fibre_anchor12, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_13 : C2 (23 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor23, fibre_anchor13, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_14 : C2 (23 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor23, fibre_anchor14, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_15 : C2 (23 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor23, fibre_anchor15, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_16 : C2 (23 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor23, fibre_anchor16, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_17 : C2 (23 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor23, fibre_anchor17, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_18 : C2 (23 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor23, fibre_anchor18, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_19 : C2 (23 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor23, fibre_anchor19, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_20 : C2 (23 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor23, fibre_anchor20, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_21 : C2 (23 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor23, fibre_anchor21, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_22 : C2 (23 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_entry23_23 : C2 (23 : Fin 24) (23 : Fin 24) = 8 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor23, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C2_row23 (c : Fin 24) : C2 23 c = if c = 23 then 8 else 0 := by
  fin_cases c
  · change C2 23 (0 : Fin 24) = 0
    exact C2_entry23_0
  · change C2 23 (1 : Fin 24) = 0
    exact C2_entry23_1
  · change C2 23 (2 : Fin 24) = 0
    exact C2_entry23_2
  · change C2 23 (3 : Fin 24) = 0
    exact C2_entry23_3
  · change C2 23 (4 : Fin 24) = 0
    exact C2_entry23_4
  · change C2 23 (5 : Fin 24) = 0
    exact C2_entry23_5
  · change C2 23 (6 : Fin 24) = 0
    exact C2_entry23_6
  · change C2 23 (7 : Fin 24) = 0
    exact C2_entry23_7
  · change C2 23 (8 : Fin 24) = 0
    exact C2_entry23_8
  · change C2 23 (9 : Fin 24) = 0
    exact C2_entry23_9
  · change C2 23 (10 : Fin 24) = 0
    exact C2_entry23_10
  · change C2 23 (11 : Fin 24) = 0
    exact C2_entry23_11
  · change C2 23 (12 : Fin 24) = 0
    exact C2_entry23_12
  · change C2 23 (13 : Fin 24) = 0
    exact C2_entry23_13
  · change C2 23 (14 : Fin 24) = 0
    exact C2_entry23_14
  · change C2 23 (15 : Fin 24) = 0
    exact C2_entry23_15
  · change C2 23 (16 : Fin 24) = 0
    exact C2_entry23_16
  · change C2 23 (17 : Fin 24) = 0
    exact C2_entry23_17
  · change C2 23 (18 : Fin 24) = 0
    exact C2_entry23_18
  · change C2 23 (19 : Fin 24) = 0
    exact C2_entry23_19
  · change C2 23 (20 : Fin 24) = 0
    exact C2_entry23_20
  · change C2 23 (21 : Fin 24) = 0
    exact C2_entry23_21
  · change C2 23 (22 : Fin 24) = 0
    exact C2_entry23_22
  · change C2 23 (23 : Fin 24) = 8
    exact C2_entry23_23
theorem C1_entry22_0 : C1 (22 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor22, fibre_anchor0, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_1 : C1 (22 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor22, fibre_anchor1, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_2 : C1 (22 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor22, fibre_anchor2, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_3 : C1 (22 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor22, fibre_anchor3, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_4 : C1 (22 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor22, fibre_anchor4, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_5 : C1 (22 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor22, fibre_anchor5, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_6 : C1 (22 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_7 : C1 (22 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_8 : C1 (22 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor22, fibre_anchor8, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_9 : C1 (22 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor22, fibre_anchor9, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_10 : C1 (22 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor22, fibre_anchor10, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_11 : C1 (22 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor22, fibre_anchor11, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_12 : C1 (22 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor22, fibre_anchor12, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_13 : C1 (22 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor22, fibre_anchor13, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_14 : C1 (22 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor22, fibre_anchor14, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_15 : C1 (22 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor22, fibre_anchor15, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_16 : C1 (22 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor22, fibre_anchor16, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_17 : C1 (22 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor22, fibre_anchor17, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_18 : C1 (22 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor22, fibre_anchor18, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_19 : C1 (22 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor22, fibre_anchor19, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_20 : C1 (22 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor22, fibre_anchor20, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_21 : C1 (22 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor22, fibre_anchor21, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_22 : C1 (22 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry22_23 : C1 (22 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_row22 (c : Fin 24) : C1 22 c = 0 := by
  fin_cases c
  · change C1 22 (0 : Fin 24) = 0
    exact C1_entry22_0
  · change C1 22 (1 : Fin 24) = 0
    exact C1_entry22_1
  · change C1 22 (2 : Fin 24) = 0
    exact C1_entry22_2
  · change C1 22 (3 : Fin 24) = 0
    exact C1_entry22_3
  · change C1 22 (4 : Fin 24) = 0
    exact C1_entry22_4
  · change C1 22 (5 : Fin 24) = 0
    exact C1_entry22_5
  · change C1 22 (6 : Fin 24) = 0
    exact C1_entry22_6
  · change C1 22 (7 : Fin 24) = 0
    exact C1_entry22_7
  · change C1 22 (8 : Fin 24) = 0
    exact C1_entry22_8
  · change C1 22 (9 : Fin 24) = 0
    exact C1_entry22_9
  · change C1 22 (10 : Fin 24) = 0
    exact C1_entry22_10
  · change C1 22 (11 : Fin 24) = 0
    exact C1_entry22_11
  · change C1 22 (12 : Fin 24) = 0
    exact C1_entry22_12
  · change C1 22 (13 : Fin 24) = 0
    exact C1_entry22_13
  · change C1 22 (14 : Fin 24) = 0
    exact C1_entry22_14
  · change C1 22 (15 : Fin 24) = 0
    exact C1_entry22_15
  · change C1 22 (16 : Fin 24) = 0
    exact C1_entry22_16
  · change C1 22 (17 : Fin 24) = 0
    exact C1_entry22_17
  · change C1 22 (18 : Fin 24) = 0
    exact C1_entry22_18
  · change C1 22 (19 : Fin 24) = 0
    exact C1_entry22_19
  · change C1 22 (20 : Fin 24) = 0
    exact C1_entry22_20
  · change C1 22 (21 : Fin 24) = 0
    exact C1_entry22_21
  · change C1 22 (22 : Fin 24) = 0
    exact C1_entry22_22
  · change C1 22 (23 : Fin 24) = 0
    exact C1_entry22_23
theorem C1_entry23_0 : C1 (23 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor23, fibre_anchor0, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_1 : C1 (23 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor23, fibre_anchor1, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_2 : C1 (23 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor23, fibre_anchor2, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_3 : C1 (23 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor23, fibre_anchor3, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_4 : C1 (23 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor23, fibre_anchor4, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_5 : C1 (23 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor23, fibre_anchor5, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_6 : C1 (23 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_7 : C1 (23 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_8 : C1 (23 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor23, fibre_anchor8, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_9 : C1 (23 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor23, fibre_anchor9, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_10 : C1 (23 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor23, fibre_anchor10, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_11 : C1 (23 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor23, fibre_anchor11, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_12 : C1 (23 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor23, fibre_anchor12, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_13 : C1 (23 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor23, fibre_anchor13, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_14 : C1 (23 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor23, fibre_anchor14, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_15 : C1 (23 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor23, fibre_anchor15, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_16 : C1 (23 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor23, fibre_anchor16, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_17 : C1 (23 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor23, fibre_anchor17, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_18 : C1 (23 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor23, fibre_anchor18, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_19 : C1 (23 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor23, fibre_anchor19, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_20 : C1 (23 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor23, fibre_anchor20, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_21 : C1 (23 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor23, fibre_anchor21, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_22 : C1 (23 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_entry23_23 : C1 (23 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor23, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C1_row23 (c : Fin 24) : C1 23 c = 0 := by
  fin_cases c
  · change C1 23 (0 : Fin 24) = 0
    exact C1_entry23_0
  · change C1 23 (1 : Fin 24) = 0
    exact C1_entry23_1
  · change C1 23 (2 : Fin 24) = 0
    exact C1_entry23_2
  · change C1 23 (3 : Fin 24) = 0
    exact C1_entry23_3
  · change C1 23 (4 : Fin 24) = 0
    exact C1_entry23_4
  · change C1 23 (5 : Fin 24) = 0
    exact C1_entry23_5
  · change C1 23 (6 : Fin 24) = 0
    exact C1_entry23_6
  · change C1 23 (7 : Fin 24) = 0
    exact C1_entry23_7
  · change C1 23 (8 : Fin 24) = 0
    exact C1_entry23_8
  · change C1 23 (9 : Fin 24) = 0
    exact C1_entry23_9
  · change C1 23 (10 : Fin 24) = 0
    exact C1_entry23_10
  · change C1 23 (11 : Fin 24) = 0
    exact C1_entry23_11
  · change C1 23 (12 : Fin 24) = 0
    exact C1_entry23_12
  · change C1 23 (13 : Fin 24) = 0
    exact C1_entry23_13
  · change C1 23 (14 : Fin 24) = 0
    exact C1_entry23_14
  · change C1 23 (15 : Fin 24) = 0
    exact C1_entry23_15
  · change C1 23 (16 : Fin 24) = 0
    exact C1_entry23_16
  · change C1 23 (17 : Fin 24) = 0
    exact C1_entry23_17
  · change C1 23 (18 : Fin 24) = 0
    exact C1_entry23_18
  · change C1 23 (19 : Fin 24) = 0
    exact C1_entry23_19
  · change C1 23 (20 : Fin 24) = 0
    exact C1_entry23_20
  · change C1 23 (21 : Fin 24) = 0
    exact C1_entry23_21
  · change C1 23 (22 : Fin 24) = 0
    exact C1_entry23_22
  · change C1 23 (23 : Fin 24) = 0
    exact C1_entry23_23
theorem C0_entry22_0 : C0 (22 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor22, fibre_anchor0, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_1 : C0 (22 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor22, fibre_anchor1, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_2 : C0 (22 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor22, fibre_anchor2, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_3 : C0 (22 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor22, fibre_anchor3, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_4 : C0 (22 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor22, fibre_anchor4, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_5 : C0 (22 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor22, fibre_anchor5, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_6 : C0 (22 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor22, fibre_anchor6, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_7 : C0 (22 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor22, fibre_anchor7, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_8 : C0 (22 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor22, fibre_anchor8, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_9 : C0 (22 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor22, fibre_anchor9, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_10 : C0 (22 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor22, fibre_anchor10, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_11 : C0 (22 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor22, fibre_anchor11, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_12 : C0 (22 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor22, fibre_anchor12, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_13 : C0 (22 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor22, fibre_anchor13, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_14 : C0 (22 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor22, fibre_anchor14, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_15 : C0 (22 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor22, fibre_anchor15, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_16 : C0 (22 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor22, fibre_anchor16, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_17 : C0 (22 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor22, fibre_anchor17, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_18 : C0 (22 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor22, fibre_anchor18, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_19 : C0 (22 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor22, fibre_anchor19, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_20 : C0 (22 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor22, fibre_anchor20, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_21 : C0 (22 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor22, fibre_anchor21, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_0, factor_adT_adXf_1_0, factor_adT_adYf_1_0, factor_adXf_adT_1_0, factor_adXf_adXf_1_0, factor_adXf_adYf_1_0, factor_adYf_adT_1_0, factor_adYf_adXf_1_0, factor_adYf_adYf_1_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_22 : C0 (22 : Fin 24) (22 : Fin 24) = 16 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, fibre_anchor22, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_1, factor_adT_adXf_1_1, factor_adT_adYf_1_1, factor_adXf_adT_1_1, factor_adXf_adXf_1_1, factor_adXf_adYf_1_1, factor_adYf_adT_1_1, factor_adYf_adXf_1_1, factor_adYf_adYf_1_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry22_23 : C0 (22 : Fin 24) (23 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_1_2, factor_adT_adXf_1_2, factor_adT_adYf_1_2, factor_adXf_adT_1_2, factor_adXf_adXf_1_2, factor_adXf_adYf_1_2, factor_adYf_adT_1_2, factor_adYf_adXf_1_2, factor_adYf_adYf_1_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_row22 (c : Fin 24) : C0 22 c = if c = 22 then 16 else 0 := by
  fin_cases c
  · change C0 22 (0 : Fin 24) = 0
    exact C0_entry22_0
  · change C0 22 (1 : Fin 24) = 0
    exact C0_entry22_1
  · change C0 22 (2 : Fin 24) = 0
    exact C0_entry22_2
  · change C0 22 (3 : Fin 24) = 0
    exact C0_entry22_3
  · change C0 22 (4 : Fin 24) = 0
    exact C0_entry22_4
  · change C0 22 (5 : Fin 24) = 0
    exact C0_entry22_5
  · change C0 22 (6 : Fin 24) = 0
    exact C0_entry22_6
  · change C0 22 (7 : Fin 24) = 0
    exact C0_entry22_7
  · change C0 22 (8 : Fin 24) = 0
    exact C0_entry22_8
  · change C0 22 (9 : Fin 24) = 0
    exact C0_entry22_9
  · change C0 22 (10 : Fin 24) = 0
    exact C0_entry22_10
  · change C0 22 (11 : Fin 24) = 0
    exact C0_entry22_11
  · change C0 22 (12 : Fin 24) = 0
    exact C0_entry22_12
  · change C0 22 (13 : Fin 24) = 0
    exact C0_entry22_13
  · change C0 22 (14 : Fin 24) = 0
    exact C0_entry22_14
  · change C0 22 (15 : Fin 24) = 0
    exact C0_entry22_15
  · change C0 22 (16 : Fin 24) = 0
    exact C0_entry22_16
  · change C0 22 (17 : Fin 24) = 0
    exact C0_entry22_17
  · change C0 22 (18 : Fin 24) = 0
    exact C0_entry22_18
  · change C0 22 (19 : Fin 24) = 0
    exact C0_entry22_19
  · change C0 22 (20 : Fin 24) = 0
    exact C0_entry22_20
  · change C0 22 (21 : Fin 24) = 0
    exact C0_entry22_21
  · change C0 22 (22 : Fin 24) = 16
    exact C0_entry22_22
  · change C0 22 (23 : Fin 24) = 0
    exact C0_entry22_23
theorem C0_entry23_0 : C0 (23 : Fin 24) (0 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor0, slot_anchor23, fibre_anchor0, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_1 : C0 (23 : Fin 24) (1 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor1, slot_anchor23, fibre_anchor1, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_2 : C0 (23 : Fin 24) (2 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor2, slot_anchor23, fibre_anchor2, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_0, factor_Kmat0_Kmat1_7_0, factor_Kmat0_Kmat2_7_0, factor_Kmat1_Kmat0_7_0, factor_Kmat1_Kmat1_7_0, factor_Kmat1_Kmat2_7_0, factor_Kmat2_Kmat0_7_0, factor_Kmat2_Kmat1_7_0, factor_Kmat2_Kmat2_7_0, factor_Nx_Kmat0_7_0, factor_Nx_Kmat1_7_0, factor_Nx_Kmat2_7_0, factor_Nw_Kmat0_7_0, factor_Nw_Kmat1_7_0, factor_Nw_Kmat2_7_0, factor_Nx_Nw_7_0, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_3 : C0 (23 : Fin 24) (3 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor3, slot_anchor23, fibre_anchor3, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_4 : C0 (23 : Fin 24) (4 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor4, slot_anchor23, fibre_anchor4, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_5 : C0 (23 : Fin 24) (5 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor5, slot_anchor23, fibre_anchor5, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_1, factor_Kmat0_Kmat1_7_1, factor_Kmat0_Kmat2_7_1, factor_Kmat1_Kmat0_7_1, factor_Kmat1_Kmat1_7_1, factor_Kmat1_Kmat2_7_1, factor_Kmat2_Kmat0_7_1, factor_Kmat2_Kmat1_7_1, factor_Kmat2_Kmat2_7_1, factor_Nx_Kmat0_7_1, factor_Nx_Kmat1_7_1, factor_Nx_Kmat2_7_1, factor_Nw_Kmat0_7_1, factor_Nw_Kmat1_7_1, factor_Nw_Kmat2_7_1, factor_Nx_Nw_7_1, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_6 : C0 (23 : Fin 24) (6 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor6, slot_anchor23, fibre_anchor6, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_7 : C0 (23 : Fin 24) (7 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor7, slot_anchor23, fibre_anchor7, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_8 : C0 (23 : Fin 24) (8 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor8, slot_anchor23, fibre_anchor8, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_2, factor_Kmat0_Kmat1_7_2, factor_Kmat0_Kmat2_7_2, factor_Kmat1_Kmat0_7_2, factor_Kmat1_Kmat1_7_2, factor_Kmat1_Kmat2_7_2, factor_Kmat2_Kmat0_7_2, factor_Kmat2_Kmat1_7_2, factor_Kmat2_Kmat2_7_2, factor_Nx_Kmat0_7_2, factor_Nx_Kmat1_7_2, factor_Nx_Kmat2_7_2, factor_Nw_Kmat0_7_2, factor_Nw_Kmat1_7_2, factor_Nw_Kmat2_7_2, factor_Nx_Nw_7_2, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_9 : C0 (23 : Fin 24) (9 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor9, slot_anchor23, fibre_anchor9, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_10 : C0 (23 : Fin 24) (10 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor10, slot_anchor23, fibre_anchor10, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_11 : C0 (23 : Fin 24) (11 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor11, slot_anchor23, fibre_anchor11, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_3, factor_Kmat0_Kmat1_7_3, factor_Kmat0_Kmat2_7_3, factor_Kmat1_Kmat0_7_3, factor_Kmat1_Kmat1_7_3, factor_Kmat1_Kmat2_7_3, factor_Kmat2_Kmat0_7_3, factor_Kmat2_Kmat1_7_3, factor_Kmat2_Kmat2_7_3, factor_Nx_Kmat0_7_3, factor_Nx_Kmat1_7_3, factor_Nx_Kmat2_7_3, factor_Nw_Kmat0_7_3, factor_Nw_Kmat1_7_3, factor_Nw_Kmat2_7_3, factor_Nx_Nw_7_3, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_12 : C0 (23 : Fin 24) (12 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor12, slot_anchor23, fibre_anchor12, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_13 : C0 (23 : Fin 24) (13 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor13, slot_anchor23, fibre_anchor13, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_14 : C0 (23 : Fin 24) (14 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor14, slot_anchor23, fibre_anchor14, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_4, factor_Kmat0_Kmat1_7_4, factor_Kmat0_Kmat2_7_4, factor_Kmat1_Kmat0_7_4, factor_Kmat1_Kmat1_7_4, factor_Kmat1_Kmat2_7_4, factor_Kmat2_Kmat0_7_4, factor_Kmat2_Kmat1_7_4, factor_Kmat2_Kmat2_7_4, factor_Nx_Kmat0_7_4, factor_Nx_Kmat1_7_4, factor_Nx_Kmat2_7_4, factor_Nw_Kmat0_7_4, factor_Nw_Kmat1_7_4, factor_Nw_Kmat2_7_4, factor_Nx_Nw_7_4, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_15 : C0 (23 : Fin 24) (15 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor15, slot_anchor23, fibre_anchor15, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_16 : C0 (23 : Fin 24) (16 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor16, slot_anchor23, fibre_anchor16, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_17 : C0 (23 : Fin 24) (17 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor17, slot_anchor23, fibre_anchor17, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_5, factor_Kmat0_Kmat1_7_5, factor_Kmat0_Kmat2_7_5, factor_Kmat1_Kmat0_7_5, factor_Kmat1_Kmat1_7_5, factor_Kmat1_Kmat2_7_5, factor_Kmat2_Kmat0_7_5, factor_Kmat2_Kmat1_7_5, factor_Kmat2_Kmat2_7_5, factor_Nx_Kmat0_7_5, factor_Nx_Kmat1_7_5, factor_Nx_Kmat2_7_5, factor_Nw_Kmat0_7_5, factor_Nw_Kmat1_7_5, factor_Nw_Kmat2_7_5, factor_Nx_Nw_7_5, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_18 : C0 (23 : Fin 24) (18 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor18, slot_anchor23, fibre_anchor18, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_19 : C0 (23 : Fin 24) (19 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor19, slot_anchor23, fibre_anchor19, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_20 : C0 (23 : Fin 24) (20 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor20, slot_anchor23, fibre_anchor20, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_6, factor_Kmat0_Kmat1_7_6, factor_Kmat0_Kmat2_7_6, factor_Kmat1_Kmat0_7_6, factor_Kmat1_Kmat1_7_6, factor_Kmat1_Kmat2_7_6, factor_Kmat2_Kmat0_7_6, factor_Kmat2_Kmat1_7_6, factor_Kmat2_Kmat2_7_6, factor_Nx_Kmat0_7_6, factor_Nx_Kmat1_7_6, factor_Nx_Kmat2_7_6, factor_Nw_Kmat0_7_6, factor_Nw_Kmat1_7_6, factor_Nw_Kmat2_7_6, factor_Nx_Nw_7_6, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_21 : C0 (23 : Fin 24) (21 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor21, slot_anchor23, fibre_anchor21, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_0, factor_adT_adXf_2_0, factor_adT_adYf_2_0, factor_adXf_adT_2_0, factor_adXf_adXf_2_0, factor_adXf_adYf_2_0, factor_adYf_adT_2_0, factor_adYf_adXf_2_0, factor_adYf_adYf_2_0]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_22 : C0 (23 : Fin 24) (22 : Fin 24) = 0 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor22, slot_anchor23, fibre_anchor22, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_1, factor_adT_adXf_2_1, factor_adT_adYf_2_1, factor_adXf_adT_2_1, factor_adXf_adXf_2_1, factor_adXf_adYf_2_1, factor_adYf_adT_2_1, factor_adYf_adXf_2_1, factor_adYf_adYf_2_1]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_entry23_23 : C0 (23 : Fin 24) (23 : Fin 24) = 16 := by
  simp only [GG, GL, LL, C4, C2, C1, C0, T, Tx, Tt, G, X, Y, L,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, kr_mul,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kr, slot_anchor23, fibre_anchor23, j_table]
  try simp only [factor_Kmat0_Kmat0_7_7, factor_Kmat0_Kmat1_7_7, factor_Kmat0_Kmat2_7_7, factor_Kmat1_Kmat0_7_7, factor_Kmat1_Kmat1_7_7, factor_Kmat1_Kmat2_7_7, factor_Kmat2_Kmat0_7_7, factor_Kmat2_Kmat1_7_7, factor_Kmat2_Kmat2_7_7, factor_Nx_Kmat0_7_7, factor_Nx_Kmat1_7_7, factor_Nx_Kmat2_7_7, factor_Nw_Kmat0_7_7, factor_Nw_Kmat1_7_7, factor_Nw_Kmat2_7_7, factor_Nx_Nw_7_7, factor_adT_adT_2_2, factor_adT_adXf_2_2, factor_adT_adYf_2_2, factor_adXf_adT_2_2, factor_adXf_adXf_2_2, factor_adXf_adYf_2_2, factor_adYf_adT_2_2, factor_adYf_adXf_2_2, factor_adYf_adYf_2_2]
  simp +decide [Fin.ext_iff, Matrix.one_apply, Nx, Nw, Kmat0, Kmat1, Kmat2,
    signedMatrix, adT, adXf, adYf]
  <;> norm_num
theorem C0_row23 (c : Fin 24) : C0 23 c = if c = 23 then 16 else 0 := by
  fin_cases c
  · change C0 23 (0 : Fin 24) = 0
    exact C0_entry23_0
  · change C0 23 (1 : Fin 24) = 0
    exact C0_entry23_1
  · change C0 23 (2 : Fin 24) = 0
    exact C0_entry23_2
  · change C0 23 (3 : Fin 24) = 0
    exact C0_entry23_3
  · change C0 23 (4 : Fin 24) = 0
    exact C0_entry23_4
  · change C0 23 (5 : Fin 24) = 0
    exact C0_entry23_5
  · change C0 23 (6 : Fin 24) = 0
    exact C0_entry23_6
  · change C0 23 (7 : Fin 24) = 0
    exact C0_entry23_7
  · change C0 23 (8 : Fin 24) = 0
    exact C0_entry23_8
  · change C0 23 (9 : Fin 24) = 0
    exact C0_entry23_9
  · change C0 23 (10 : Fin 24) = 0
    exact C0_entry23_10
  · change C0 23 (11 : Fin 24) = 0
    exact C0_entry23_11
  · change C0 23 (12 : Fin 24) = 0
    exact C0_entry23_12
  · change C0 23 (13 : Fin 24) = 0
    exact C0_entry23_13
  · change C0 23 (14 : Fin 24) = 0
    exact C0_entry23_14
  · change C0 23 (15 : Fin 24) = 0
    exact C0_entry23_15
  · change C0 23 (16 : Fin 24) = 0
    exact C0_entry23_16
  · change C0 23 (17 : Fin 24) = 0
    exact C0_entry23_17
  · change C0 23 (18 : Fin 24) = 0
    exact C0_entry23_18
  · change C0 23 (19 : Fin 24) = 0
    exact C0_entry23_19
  · change C0 23 (20 : Fin 24) = 0
    exact C0_entry23_20
  · change C0 23 (21 : Fin 24) = 0
    exact C0_entry23_21
  · change C0 23 (22 : Fin 24) = 0
    exact C0_entry23_22
  · change C0 23 (23 : Fin 24) = 16
    exact C0_entry23_23
theorem E_re22 (h : ℝ) (c : Fin 24) : (E h 22 c).re =
    if c = 8 then offE h else if c = 22 then diagE h else 0 := by
  simp only [E, gram, Mn_square]
  simp only [Mn, normal_form,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.ofRealHom_eq_coe]
  rw [GG_row22, GL_row22, LL_row22, G_row22, L_row22,
    C4_row22, C2_row22, C1_row22, C0_row22]
  by_cases h8 : c = 8
  · subst c; simp +decide [offE, diagE, div_eq_mul_inv]; ring
  · by_cases h22 : c = 22
    · subst c; simp +decide [offE, diagE, div_eq_mul_inv]; ring
    · simp +decide [h8, h22, Ne.symm h22, div_eq_mul_inv]

theorem E_re23 (h : ℝ) (c : Fin 24) : (E h 23 c).re =
    if c = 7 then -offE h else if c = 23 then diagE h else 0 := by
  simp only [E, gram, Mn_square]
  simp only [Mn, normal_form,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.ofRealHom_eq_coe]
  rw [GG_row23, GL_row23, LL_row23, G_row23, L_row23,
    C4_row23, C2_row23, C1_row23, C0_row23]
  by_cases h7 : c = 7
  · subst c; simp +decide [offE, diagE, div_eq_mul_inv]; ring
  · by_cases h23 : c = 23
    · subst c; simp +decide [offE, diagE, div_eq_mul_inv]; ring
    · simp +decide [h7, h23, Ne.symm h23, div_eq_mul_inv]

theorem E_im22 (h : ℝ) (c : Fin 24) : (E h 22 c).im =
    if c = 7 then imagA h else if c = 23 then imagB h else 0 := by
  simp only [E, gram, Mn_square]
  simp only [Mn, normal_form,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.ofRealHom_eq_coe]
  rw [G_row22, L_row22]
  by_cases h7 : c = 7
  · subst c; simp +decide [imagA, imagB, div_eq_mul_inv]; ring
  · by_cases h23 : c = 23
    · subst c; simp +decide [imagA, imagB, div_eq_mul_inv]; ring
    · by_cases hr : c = 22
      · subst c; simp +decide [div_eq_mul_inv]
      · simp +decide [h7, h23, hr, Ne.symm hr, div_eq_mul_inv]

theorem E_im23 (h : ℝ) (c : Fin 24) : (E h 23 c).im =
    if c = 8 then imagA h else if c = 22 then -imagB h else 0 := by
  simp only [E, gram, Mn_square]
  simp only [Mn, normal_form,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.ofRealHom_eq_coe]
  rw [G_row23, L_row23]
  by_cases h8 : c = 8
  · subst c; simp +decide [imagA, imagB, div_eq_mul_inv]; ring
  · by_cases h22 : c = 22
    · subst c; simp +decide [imagA, imagB, div_eq_mul_inv]; ring
    · by_cases hr : c = 23
      · subst c; simp +decide [div_eq_mul_inv]
      · simp +decide [h8, h22, hr, Ne.symm hr, div_eq_mul_inv]

theorem Er_row22 (h : ℝ) (c : Fin 48) : Er h 22 c = if c = 8 then offE h else if c = 22 then diagE h else if c = 31 then -imagA h else if c = 47 then -imagB h else 0 := by
  fin_cases c
  · change (E h 22 (0 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (1 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (2 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (3 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (4 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (5 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (6 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (7 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (8 : Fin 24)).re = offE h
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (9 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (10 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (11 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (12 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (13 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (14 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (15 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (16 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (17 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (18 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (19 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (20 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (21 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (22 : Fin 24)).re = diagE h
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (23 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (0 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (1 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (2 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (3 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (4 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (5 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (6 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (7 : Fin 24)).im = -imagA h
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (8 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (9 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (10 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (11 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (12 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (13 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (14 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (15 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (16 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (17 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (18 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (19 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (20 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (21 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (22 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change -(E h 22 (23 : Fin 24)).im = -imagB h
    rw [E_im22]
    simp +decide [Fin.ext_iff]
theorem Er_row46 (h : ℝ) (c : Fin 48) : Er h 46 c = if c = 7 then imagA h else if c = 23 then imagB h else if c = 32 then offE h else if c = 46 then diagE h else 0 := by
  fin_cases c
  · change (E h 22 (0 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (1 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (2 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (3 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (4 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (5 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (6 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (7 : Fin 24)).im = imagA h
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (8 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (9 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (10 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (11 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (12 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (13 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (14 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (15 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (16 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (17 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (18 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (19 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (20 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (21 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (22 : Fin 24)).im = 0
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (23 : Fin 24)).im = imagB h
    rw [E_im22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (0 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (1 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (2 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (3 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (4 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (5 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (6 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (7 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (8 : Fin 24)).re = offE h
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (9 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (10 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (11 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (12 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (13 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (14 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (15 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (16 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (17 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (18 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (19 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (20 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (21 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (22 : Fin 24)).re = diagE h
    rw [E_re22]
    simp +decide [Fin.ext_iff]
  · change (E h 22 (23 : Fin 24)).re = 0
    rw [E_re22]
    simp +decide [Fin.ext_iff]
theorem Er_row23 (h : ℝ) (c : Fin 48) : Er h 23 c = if c = 7 then -offE h else if c = 23 then diagE h else if c = 32 then -imagA h else if c = 46 then imagB h else 0 := by
  fin_cases c
  · change (E h 23 (0 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (1 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (2 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (3 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (4 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (5 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (6 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (7 : Fin 24)).re = -offE h
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (8 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (9 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (10 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (11 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (12 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (13 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (14 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (15 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (16 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (17 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (18 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (19 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (20 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (21 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (22 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (23 : Fin 24)).re = diagE h
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (0 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (1 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (2 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (3 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (4 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (5 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (6 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (7 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (8 : Fin 24)).im = -imagA h
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (9 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (10 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (11 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (12 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (13 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (14 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (15 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (16 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (17 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (18 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (19 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (20 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (21 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (22 : Fin 24)).im = imagB h
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change -(E h 23 (23 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
theorem Er_row47 (h : ℝ) (c : Fin 48) : Er h 47 c = if c = 8 then imagA h else if c = 22 then -imagB h else if c = 31 then -offE h else if c = 47 then diagE h else 0 := by
  fin_cases c
  · change (E h 23 (0 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (1 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (2 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (3 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (4 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (5 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (6 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (7 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (8 : Fin 24)).im = imagA h
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (9 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (10 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (11 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (12 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (13 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (14 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (15 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (16 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (17 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (18 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (19 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (20 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (21 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (22 : Fin 24)).im = -imagB h
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (23 : Fin 24)).im = 0
    rw [E_im23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (0 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (1 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (2 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (3 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (4 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (5 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (6 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (7 : Fin 24)).re = -offE h
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (8 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (9 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (10 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (11 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (12 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (13 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (14 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (15 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (16 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (17 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (18 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (19 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (20 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (21 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (22 : Fin 24)).re = 0
    rw [E_re23]
    simp +decide [Fin.ext_iff]
  · change (E h 23 (23 : Fin 24)).re = diagE h
    rw [E_re23]
    simp +decide [Fin.ext_iff]
theorem literal_low074_mode_2_row_22
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 22 ∨ i.val = 46) :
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
  · have hie : i = (22 : Fin 48) := Fin.ext hi
    subst i
    rw [Q_row22, Er_row22]
    simp only [mul_ite, mul_zero, mul_neg,
      ← clear_diagP z hz0 hz1, ← clear_offP z hz0 hz1,
      ← clear_imagAP z hz0 hz1, ← clear_imagBP z hz0 hz1]
  · have hie : i = (46 : Fin 48) := Fin.ext hi
    subst i
    rw [Q_row46, Er_row46]
    simp only [mul_ite, mul_zero, mul_neg,
      ← clear_diagP z hz0 hz1, ← clear_offP z hz0 hz1,
      ← clear_imagAP z hz0 hz1, ← clear_imagBP z hz0 hz1]

theorem literal_low074_mode_2_row_23
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 23 ∨ i.val = 47) :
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
  · have hie : i = (23 : Fin 48) := Fin.ext hi
    subst i
    rw [Q_row23, Er_row23]
    simp only [mul_ite, mul_zero, mul_neg,
      ← clear_diagP z hz0 hz1, ← clear_offP z hz0 hz1,
      ← clear_imagAP z hz0 hz1, ← clear_imagBP z hz0 hz1]
  · have hie : i = (47 : Fin 48) := Fin.ext hi
    subst i
    rw [Q_row47, Er_row47]
    simp only [mul_ite, mul_zero, mul_neg,
      ← clear_diagP z hz0 hz1, ← clear_offP z hz0 hz1,
      ← clear_imagAP z hz0 hz1, ← clear_imagBP z hz0 hz1]


end CPhysLow074Mode2Rows22_23Clearing240
