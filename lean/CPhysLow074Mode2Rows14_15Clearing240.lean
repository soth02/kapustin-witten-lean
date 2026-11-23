import CPhysLow074Mode2Rows14_15Data
import CPhysLow074Mode2Rows14_15Algebra
import CPhysLow074Mode2Rows14_15Parts
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows14_15Clearing240
noncomputable def idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]
noncomputable def tab : Fin 8 → B557.Raw3 := ![B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7]
noncomputable def Q (z : ℝ) : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
  ∑ g : Fin 8, if i.val ∈ idx g ∧ j.val ∈ idx g then
    B557.pev (B557.pget (tab g) ((idx g).idxOf i.val) ((idx g).idxOf j.val)) z else 0
theorem Q_14_0 (z : ℝ) : Q z 14 0 = PA z 14 0 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (0 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 0)) z else 0) = PA z 14 0
  simp only [PA, PB, GL_14_0]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_0, C2_14_0, C1_14_0, C0_14_0, GG_14_0, GL_14_0, LL_14_0, G_14_0, L_14_0, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_1 (z : ℝ) : Q z 14 1 = PA z 14 1 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (1 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 1)) z else 0) = PA z 14 1
  simp only [PA, PB, GL_14_1]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_1, C2_14_1, C1_14_1, C0_14_1, GG_14_1, GL_14_1, LL_14_1, G_14_1, L_14_1, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_2 (z : ℝ) : Q z 14 2 = PA z 14 2 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (2 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 2)) z else 0) = PA z 14 2
  simp only [PA, PB, GL_14_2]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_2, C2_14_2, C1_14_2, C0_14_2, GG_14_2, GL_14_2, LL_14_2, G_14_2, L_14_2, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_3 (z : ℝ) : Q z 14 3 = PA z 14 3 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (3 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 3)) z else 0) = PA z 14 3
  simp only [PA, PB, GL_14_3]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_3, C2_14_3, C1_14_3, C0_14_3, GG_14_3, GL_14_3, LL_14_3, G_14_3, L_14_3, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_4 (z : ℝ) : Q z 14 4 = PA z 14 4 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (4 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 4)) z else 0) = PA z 14 4
  simp only [PA, PB, GL_14_4]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_4, C2_14_4, C1_14_4, C0_14_4, GG_14_4, GL_14_4, LL_14_4, G_14_4, L_14_4, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_5 (z : ℝ) : Q z 14 5 = PA z 14 5 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (5 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 5)) z else 0) = PA z 14 5
  simp only [PA, PB, GL_14_5]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_5, C2_14_5, C1_14_5, C0_14_5, GG_14_5, GL_14_5, LL_14_5, G_14_5, L_14_5, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_6 (z : ℝ) : Q z 14 6 = PA z 14 6 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (6 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 6)) z else 0) = PA z 14 6
  simp only [PA, PB, GL_14_6]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_6, C2_14_6, C1_14_6, C0_14_6, GG_14_6, GL_14_6, LL_14_6, G_14_6, L_14_6, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_7 (z : ℝ) : Q z 14 7 = PA z 14 7 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (7 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 7)) z else 0) = PA z 14 7
  simp only [PA, PB, GL_14_7]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_7, C2_14_7, C1_14_7, C0_14_7, GG_14_7, GL_14_7, LL_14_7, G_14_7, L_14_7, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_8 (z : ℝ) : Q z 14 8 = PA z 14 8 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (8 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 8)) z else 0) = PA z 14 8
  simp only [PA, PB, GL_14_8]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_8, C2_14_8, C1_14_8, C0_14_8, GG_14_8, GL_14_8, LL_14_8, G_14_8, L_14_8, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_9 (z : ℝ) : Q z 14 9 = PA z 14 9 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (9 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 9)) z else 0) = PA z 14 9
  simp only [PA, PB, GL_14_9]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_9, C2_14_9, C1_14_9, C0_14_9, GG_14_9, GL_14_9, LL_14_9, G_14_9, L_14_9, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_10 (z : ℝ) : Q z 14 10 = PA z 14 10 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (10 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 10)) z else 0) = PA z 14 10
  simp only [PA, PB, GL_14_10]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_10, C2_14_10, C1_14_10, C0_14_10, GG_14_10, GL_14_10, LL_14_10, G_14_10, L_14_10, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_11 (z : ℝ) : Q z 14 11 = PA z 14 11 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (11 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 11)) z else 0) = PA z 14 11
  simp only [PA, PB, GL_14_11]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_11, C2_14_11, C1_14_11, C0_14_11, GG_14_11, GL_14_11, LL_14_11, G_14_11, L_14_11, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_12 (z : ℝ) : Q z 14 12 = PA z 14 12 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (12 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 12)) z else 0) = PA z 14 12
  simp only [PA, PB, GL_14_12]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_12, C2_14_12, C1_14_12, C0_14_12, GG_14_12, GL_14_12, LL_14_12, G_14_12, L_14_12, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_13 (z : ℝ) : Q z 14 13 = PA z 14 13 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (13 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 13)) z else 0) = PA z 14 13
  simp only [PA, PB, GL_14_13]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_13, C2_14_13, C1_14_13, C0_14_13, GG_14_13, GL_14_13, LL_14_13, G_14_13, L_14_13, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_14 (z : ℝ) : Q z 14 14 = PA z 14 14 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (14 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 14)) z else 0) = PA z 14 14
  simp only [PA, PB, GL_14_14]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_14, C2_14_14, C1_14_14, C0_14_14, GG_14_14, GL_14_14, LL_14_14, G_14_14, L_14_14, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_15 (z : ℝ) : Q z 14 15 = PA z 14 15 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (15 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 15)) z else 0) = PA z 14 15
  simp only [PA, PB, GL_14_15]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_15, C2_14_15, C1_14_15, C0_14_15, GG_14_15, GL_14_15, LL_14_15, G_14_15, L_14_15, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_16 (z : ℝ) : Q z 14 16 = PA z 14 16 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (16 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 16)) z else 0) = PA z 14 16
  simp only [PA, PB, GL_14_16]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_16, C2_14_16, C1_14_16, C0_14_16, GG_14_16, GL_14_16, LL_14_16, G_14_16, L_14_16, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_17 (z : ℝ) : Q z 14 17 = PA z 14 17 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (17 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 17)) z else 0) = PA z 14 17
  simp only [PA, PB, GL_14_17]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_17, C2_14_17, C1_14_17, C0_14_17, GG_14_17, GL_14_17, LL_14_17, G_14_17, L_14_17, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_18 (z : ℝ) : Q z 14 18 = PA z 14 18 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (18 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 18)) z else 0) = PA z 14 18
  simp only [PA, PB, GL_14_18]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_18, C2_14_18, C1_14_18, C0_14_18, GG_14_18, GL_14_18, LL_14_18, G_14_18, L_14_18, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_19 (z : ℝ) : Q z 14 19 = PA z 14 19 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (19 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 19)) z else 0) = PA z 14 19
  simp only [PA, PB, GL_14_19]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_19, C2_14_19, C1_14_19, C0_14_19, GG_14_19, GL_14_19, LL_14_19, G_14_19, L_14_19, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_20 (z : ℝ) : Q z 14 20 = PA z 14 20 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (20 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 20)) z else 0) = PA z 14 20
  simp only [PA, PB, GL_14_20]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_20, C2_14_20, C1_14_20, C0_14_20, GG_14_20, GL_14_20, LL_14_20, G_14_20, L_14_20, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_21 (z : ℝ) : Q z 14 21 = PA z 14 21 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (21 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 21)) z else 0) = PA z 14 21
  simp only [PA, PB, GL_14_21]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_21, C2_14_21, C1_14_21, C0_14_21, GG_14_21, GL_14_21, LL_14_21, G_14_21, L_14_21, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_22 (z : ℝ) : Q z 14 22 = PA z 14 22 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (22 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 22)) z else 0) = PA z 14 22
  simp only [PA, PB, GL_14_22]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_22, C2_14_22, C1_14_22, C0_14_22, GG_14_22, GL_14_22, LL_14_22, G_14_22, L_14_22, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_23 (z : ℝ) : Q z 14 23 = PA z 14 23 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (23 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 23)) z else 0) = PA z 14 23
  simp only [PA, PB, GL_14_23]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_23, C2_14_23, C1_14_23, C0_14_23, GG_14_23, GL_14_23, LL_14_23, G_14_23, L_14_23, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_24 (z : ℝ) : Q z 14 24 = -PB z 14 0 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (24 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 24)) z else 0) = -PB z 14 0
  simp only [PA, PB, GL_14_0]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_0, C2_14_0, C1_14_0, C0_14_0, GG_14_0, GL_14_0, LL_14_0, G_14_0, L_14_0, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_25 (z : ℝ) : Q z 14 25 = -PB z 14 1 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (25 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 25)) z else 0) = -PB z 14 1
  simp only [PA, PB, GL_14_1]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_1, C2_14_1, C1_14_1, C0_14_1, GG_14_1, GL_14_1, LL_14_1, G_14_1, L_14_1, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_26 (z : ℝ) : Q z 14 26 = -PB z 14 2 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (26 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 26)) z else 0) = -PB z 14 2
  simp only [PA, PB, GL_14_2]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_2, C2_14_2, C1_14_2, C0_14_2, GG_14_2, GL_14_2, LL_14_2, G_14_2, L_14_2, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_27 (z : ℝ) : Q z 14 27 = -PB z 14 3 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (27 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 27)) z else 0) = -PB z 14 3
  simp only [PA, PB, GL_14_3]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_3, C2_14_3, C1_14_3, C0_14_3, GG_14_3, GL_14_3, LL_14_3, G_14_3, L_14_3, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_28 (z : ℝ) : Q z 14 28 = -PB z 14 4 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (28 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 28)) z else 0) = -PB z 14 4
  simp only [PA, PB, GL_14_4]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_4, C2_14_4, C1_14_4, C0_14_4, GG_14_4, GL_14_4, LL_14_4, G_14_4, L_14_4, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_29 (z : ℝ) : Q z 14 29 = -PB z 14 5 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (29 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 29)) z else 0) = -PB z 14 5
  simp only [PA, PB, GL_14_5]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_5, C2_14_5, C1_14_5, C0_14_5, GG_14_5, GL_14_5, LL_14_5, G_14_5, L_14_5, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_30 (z : ℝ) : Q z 14 30 = -PB z 14 6 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (30 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 30)) z else 0) = -PB z 14 6
  simp only [PA, PB, GL_14_6]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_6, C2_14_6, C1_14_6, C0_14_6, GG_14_6, GL_14_6, LL_14_6, G_14_6, L_14_6, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_31 (z : ℝ) : Q z 14 31 = -PB z 14 7 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (31 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 31)) z else 0) = -PB z 14 7
  simp only [PA, PB, GL_14_7]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_7, C2_14_7, C1_14_7, C0_14_7, GG_14_7, GL_14_7, LL_14_7, G_14_7, L_14_7, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_32 (z : ℝ) : Q z 14 32 = -PB z 14 8 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (32 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 32)) z else 0) = -PB z 14 8
  simp only [PA, PB, GL_14_8]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_8, C2_14_8, C1_14_8, C0_14_8, GG_14_8, GL_14_8, LL_14_8, G_14_8, L_14_8, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_33 (z : ℝ) : Q z 14 33 = -PB z 14 9 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (33 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 33)) z else 0) = -PB z 14 9
  simp only [PA, PB, GL_14_9]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_9, C2_14_9, C1_14_9, C0_14_9, GG_14_9, GL_14_9, LL_14_9, G_14_9, L_14_9, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_34 (z : ℝ) : Q z 14 34 = -PB z 14 10 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (34 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 34)) z else 0) = -PB z 14 10
  simp only [PA, PB, GL_14_10]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_10, C2_14_10, C1_14_10, C0_14_10, GG_14_10, GL_14_10, LL_14_10, G_14_10, L_14_10, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_35 (z : ℝ) : Q z 14 35 = -PB z 14 11 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (35 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 35)) z else 0) = -PB z 14 11
  simp only [PA, PB, GL_14_11]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_11, C2_14_11, C1_14_11, C0_14_11, GG_14_11, GL_14_11, LL_14_11, G_14_11, L_14_11, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_36 (z : ℝ) : Q z 14 36 = -PB z 14 12 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (36 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 36)) z else 0) = -PB z 14 12
  simp only [PA, PB, GL_14_12]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_12, C2_14_12, C1_14_12, C0_14_12, GG_14_12, GL_14_12, LL_14_12, G_14_12, L_14_12, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_37 (z : ℝ) : Q z 14 37 = -PB z 14 13 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (37 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 37)) z else 0) = -PB z 14 13
  simp only [PA, PB, GL_14_13]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_13, C2_14_13, C1_14_13, C0_14_13, GG_14_13, GL_14_13, LL_14_13, G_14_13, L_14_13, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_38 (z : ℝ) : Q z 14 38 = -PB z 14 14 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (38 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 38)) z else 0) = -PB z 14 14
  simp only [PA, PB, GL_14_14]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_14, C2_14_14, C1_14_14, C0_14_14, GG_14_14, GL_14_14, LL_14_14, G_14_14, L_14_14, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_39 (z : ℝ) : Q z 14 39 = -PB z 14 15 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (39 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 39)) z else 0) = -PB z 14 15
  simp only [PA, PB, GL_14_15]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_15, C2_14_15, C1_14_15, C0_14_15, GG_14_15, GL_14_15, LL_14_15, G_14_15, L_14_15, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_40 (z : ℝ) : Q z 14 40 = -PB z 14 16 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (40 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 40)) z else 0) = -PB z 14 16
  simp only [PA, PB, GL_14_16]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_16, C2_14_16, C1_14_16, C0_14_16, GG_14_16, GL_14_16, LL_14_16, G_14_16, L_14_16, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_41 (z : ℝ) : Q z 14 41 = -PB z 14 17 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (41 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 41)) z else 0) = -PB z 14 17
  simp only [PA, PB, GL_14_17]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_17, C2_14_17, C1_14_17, C0_14_17, GG_14_17, GL_14_17, LL_14_17, G_14_17, L_14_17, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_42 (z : ℝ) : Q z 14 42 = -PB z 14 18 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (42 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 42)) z else 0) = -PB z 14 18
  simp only [PA, PB, GL_14_18]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_18, C2_14_18, C1_14_18, C0_14_18, GG_14_18, GL_14_18, LL_14_18, G_14_18, L_14_18, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_43 (z : ℝ) : Q z 14 43 = -PB z 14 19 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (43 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 43)) z else 0) = -PB z 14 19
  simp only [PA, PB, GL_14_19]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_19, C2_14_19, C1_14_19, C0_14_19, GG_14_19, GL_14_19, LL_14_19, G_14_19, L_14_19, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_44 (z : ℝ) : Q z 14 44 = -PB z 14 20 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (44 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 44)) z else 0) = -PB z 14 20
  simp only [PA, PB, GL_14_20]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_20, C2_14_20, C1_14_20, C0_14_20, GG_14_20, GL_14_20, LL_14_20, G_14_20, L_14_20, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_45 (z : ℝ) : Q z 14 45 = -PB z 14 21 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (45 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 45)) z else 0) = -PB z 14 21
  simp only [PA, PB, GL_14_21]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_21, C2_14_21, C1_14_21, C0_14_21, GG_14_21, GL_14_21, LL_14_21, G_14_21, L_14_21, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_46 (z : ℝ) : Q z 14 46 = -PB z 14 22 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (46 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 46)) z else 0) = -PB z 14 22
  simp only [PA, PB, GL_14_22]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_22, C2_14_22, C1_14_22, C0_14_22, GG_14_22, GL_14_22, LL_14_22, G_14_22, L_14_22, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_14_47 (z : ℝ) : Q z 14 47 = -PB z 14 23 := by
  change (∑ g : Fin 8, if (14 : ℕ) ∈ idx g ∧ (47 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 14) ((idx g).idxOf 47)) z else 0) = -PB z 14 23
  simp only [PA, PB, GL_14_23]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_23, C2_14_23, C1_14_23, C0_14_23, GG_14_23, GL_14_23, LL_14_23, G_14_23, L_14_23, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_row_14 (z : ℝ) (j : Fin 48) : Q z 14 j = if j.val < 24 then PA z 14 ⟨j.val % 24, by omega⟩ else -PB z 14 ⟨j.val % 24, by omega⟩ := by
  fin_cases j
  · exact Q_14_0 z
  · exact Q_14_1 z
  · exact Q_14_2 z
  · exact Q_14_3 z
  · exact Q_14_4 z
  · exact Q_14_5 z
  · exact Q_14_6 z
  · exact Q_14_7 z
  · exact Q_14_8 z
  · exact Q_14_9 z
  · exact Q_14_10 z
  · exact Q_14_11 z
  · exact Q_14_12 z
  · exact Q_14_13 z
  · exact Q_14_14 z
  · exact Q_14_15 z
  · exact Q_14_16 z
  · exact Q_14_17 z
  · exact Q_14_18 z
  · exact Q_14_19 z
  · exact Q_14_20 z
  · exact Q_14_21 z
  · exact Q_14_22 z
  · exact Q_14_23 z
  · exact Q_14_24 z
  · exact Q_14_25 z
  · exact Q_14_26 z
  · exact Q_14_27 z
  · exact Q_14_28 z
  · exact Q_14_29 z
  · exact Q_14_30 z
  · exact Q_14_31 z
  · exact Q_14_32 z
  · exact Q_14_33 z
  · exact Q_14_34 z
  · exact Q_14_35 z
  · exact Q_14_36 z
  · exact Q_14_37 z
  · exact Q_14_38 z
  · exact Q_14_39 z
  · exact Q_14_40 z
  · exact Q_14_41 z
  · exact Q_14_42 z
  · exact Q_14_43 z
  · exact Q_14_44 z
  · exact Q_14_45 z
  · exact Q_14_46 z
  · exact Q_14_47 z
theorem Q_38_0 (z : ℝ) : Q z 38 0 = PB z 14 0 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (0 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 0)) z else 0) = PB z 14 0
  simp only [PA, PB, GL_14_0]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_0, C2_14_0, C1_14_0, C0_14_0, GG_14_0, GL_14_0, LL_14_0, G_14_0, L_14_0, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_1 (z : ℝ) : Q z 38 1 = PB z 14 1 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (1 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 1)) z else 0) = PB z 14 1
  simp only [PA, PB, GL_14_1]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_1, C2_14_1, C1_14_1, C0_14_1, GG_14_1, GL_14_1, LL_14_1, G_14_1, L_14_1, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_2 (z : ℝ) : Q z 38 2 = PB z 14 2 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (2 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 2)) z else 0) = PB z 14 2
  simp only [PA, PB, GL_14_2]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_2, C2_14_2, C1_14_2, C0_14_2, GG_14_2, GL_14_2, LL_14_2, G_14_2, L_14_2, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_3 (z : ℝ) : Q z 38 3 = PB z 14 3 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (3 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 3)) z else 0) = PB z 14 3
  simp only [PA, PB, GL_14_3]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_3, C2_14_3, C1_14_3, C0_14_3, GG_14_3, GL_14_3, LL_14_3, G_14_3, L_14_3, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_4 (z : ℝ) : Q z 38 4 = PB z 14 4 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (4 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 4)) z else 0) = PB z 14 4
  simp only [PA, PB, GL_14_4]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_4, C2_14_4, C1_14_4, C0_14_4, GG_14_4, GL_14_4, LL_14_4, G_14_4, L_14_4, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_5 (z : ℝ) : Q z 38 5 = PB z 14 5 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (5 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 5)) z else 0) = PB z 14 5
  simp only [PA, PB, GL_14_5]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_5, C2_14_5, C1_14_5, C0_14_5, GG_14_5, GL_14_5, LL_14_5, G_14_5, L_14_5, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_6 (z : ℝ) : Q z 38 6 = PB z 14 6 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (6 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 6)) z else 0) = PB z 14 6
  simp only [PA, PB, GL_14_6]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_6, C2_14_6, C1_14_6, C0_14_6, GG_14_6, GL_14_6, LL_14_6, G_14_6, L_14_6, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_7 (z : ℝ) : Q z 38 7 = PB z 14 7 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (7 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 7)) z else 0) = PB z 14 7
  simp only [PA, PB, GL_14_7]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_7, C2_14_7, C1_14_7, C0_14_7, GG_14_7, GL_14_7, LL_14_7, G_14_7, L_14_7, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_8 (z : ℝ) : Q z 38 8 = PB z 14 8 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (8 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 8)) z else 0) = PB z 14 8
  simp only [PA, PB, GL_14_8]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_8, C2_14_8, C1_14_8, C0_14_8, GG_14_8, GL_14_8, LL_14_8, G_14_8, L_14_8, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_9 (z : ℝ) : Q z 38 9 = PB z 14 9 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (9 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 9)) z else 0) = PB z 14 9
  simp only [PA, PB, GL_14_9]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_9, C2_14_9, C1_14_9, C0_14_9, GG_14_9, GL_14_9, LL_14_9, G_14_9, L_14_9, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_10 (z : ℝ) : Q z 38 10 = PB z 14 10 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (10 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 10)) z else 0) = PB z 14 10
  simp only [PA, PB, GL_14_10]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_10, C2_14_10, C1_14_10, C0_14_10, GG_14_10, GL_14_10, LL_14_10, G_14_10, L_14_10, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_11 (z : ℝ) : Q z 38 11 = PB z 14 11 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (11 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 11)) z else 0) = PB z 14 11
  simp only [PA, PB, GL_14_11]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_11, C2_14_11, C1_14_11, C0_14_11, GG_14_11, GL_14_11, LL_14_11, G_14_11, L_14_11, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_12 (z : ℝ) : Q z 38 12 = PB z 14 12 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (12 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 12)) z else 0) = PB z 14 12
  simp only [PA, PB, GL_14_12]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_12, C2_14_12, C1_14_12, C0_14_12, GG_14_12, GL_14_12, LL_14_12, G_14_12, L_14_12, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_13 (z : ℝ) : Q z 38 13 = PB z 14 13 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (13 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 13)) z else 0) = PB z 14 13
  simp only [PA, PB, GL_14_13]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_13, C2_14_13, C1_14_13, C0_14_13, GG_14_13, GL_14_13, LL_14_13, G_14_13, L_14_13, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_14 (z : ℝ) : Q z 38 14 = PB z 14 14 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (14 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 14)) z else 0) = PB z 14 14
  simp only [PA, PB, GL_14_14]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_14, C2_14_14, C1_14_14, C0_14_14, GG_14_14, GL_14_14, LL_14_14, G_14_14, L_14_14, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_15 (z : ℝ) : Q z 38 15 = PB z 14 15 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (15 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 15)) z else 0) = PB z 14 15
  simp only [PA, PB, GL_14_15]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_15, C2_14_15, C1_14_15, C0_14_15, GG_14_15, GL_14_15, LL_14_15, G_14_15, L_14_15, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_16 (z : ℝ) : Q z 38 16 = PB z 14 16 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (16 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 16)) z else 0) = PB z 14 16
  simp only [PA, PB, GL_14_16]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_16, C2_14_16, C1_14_16, C0_14_16, GG_14_16, GL_14_16, LL_14_16, G_14_16, L_14_16, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_17 (z : ℝ) : Q z 38 17 = PB z 14 17 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (17 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 17)) z else 0) = PB z 14 17
  simp only [PA, PB, GL_14_17]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_17, C2_14_17, C1_14_17, C0_14_17, GG_14_17, GL_14_17, LL_14_17, G_14_17, L_14_17, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_18 (z : ℝ) : Q z 38 18 = PB z 14 18 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (18 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 18)) z else 0) = PB z 14 18
  simp only [PA, PB, GL_14_18]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_18, C2_14_18, C1_14_18, C0_14_18, GG_14_18, GL_14_18, LL_14_18, G_14_18, L_14_18, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_19 (z : ℝ) : Q z 38 19 = PB z 14 19 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (19 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 19)) z else 0) = PB z 14 19
  simp only [PA, PB, GL_14_19]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_19, C2_14_19, C1_14_19, C0_14_19, GG_14_19, GL_14_19, LL_14_19, G_14_19, L_14_19, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_20 (z : ℝ) : Q z 38 20 = PB z 14 20 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (20 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 20)) z else 0) = PB z 14 20
  simp only [PA, PB, GL_14_20]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_20, C2_14_20, C1_14_20, C0_14_20, GG_14_20, GL_14_20, LL_14_20, G_14_20, L_14_20, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_21 (z : ℝ) : Q z 38 21 = PB z 14 21 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (21 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 21)) z else 0) = PB z 14 21
  simp only [PA, PB, GL_14_21]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_21, C2_14_21, C1_14_21, C0_14_21, GG_14_21, GL_14_21, LL_14_21, G_14_21, L_14_21, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_22 (z : ℝ) : Q z 38 22 = PB z 14 22 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (22 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 22)) z else 0) = PB z 14 22
  simp only [PA, PB, GL_14_22]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_22, C2_14_22, C1_14_22, C0_14_22, GG_14_22, GL_14_22, LL_14_22, G_14_22, L_14_22, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_23 (z : ℝ) : Q z 38 23 = PB z 14 23 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (23 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 23)) z else 0) = PB z 14 23
  simp only [PA, PB, GL_14_23]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_23, C2_14_23, C1_14_23, C0_14_23, GG_14_23, GL_14_23, LL_14_23, G_14_23, L_14_23, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_24 (z : ℝ) : Q z 38 24 = PA z 14 0 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (24 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 24)) z else 0) = PA z 14 0
  simp only [PA, PB, GL_14_0]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_0, C2_14_0, C1_14_0, C0_14_0, GG_14_0, GL_14_0, LL_14_0, G_14_0, L_14_0, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_25 (z : ℝ) : Q z 38 25 = PA z 14 1 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (25 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 25)) z else 0) = PA z 14 1
  simp only [PA, PB, GL_14_1]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_1, C2_14_1, C1_14_1, C0_14_1, GG_14_1, GL_14_1, LL_14_1, G_14_1, L_14_1, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_26 (z : ℝ) : Q z 38 26 = PA z 14 2 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (26 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 26)) z else 0) = PA z 14 2
  simp only [PA, PB, GL_14_2]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_2, C2_14_2, C1_14_2, C0_14_2, GG_14_2, GL_14_2, LL_14_2, G_14_2, L_14_2, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_27 (z : ℝ) : Q z 38 27 = PA z 14 3 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (27 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 27)) z else 0) = PA z 14 3
  simp only [PA, PB, GL_14_3]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_3, C2_14_3, C1_14_3, C0_14_3, GG_14_3, GL_14_3, LL_14_3, G_14_3, L_14_3, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_28 (z : ℝ) : Q z 38 28 = PA z 14 4 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (28 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 28)) z else 0) = PA z 14 4
  simp only [PA, PB, GL_14_4]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_4, C2_14_4, C1_14_4, C0_14_4, GG_14_4, GL_14_4, LL_14_4, G_14_4, L_14_4, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_29 (z : ℝ) : Q z 38 29 = PA z 14 5 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (29 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 29)) z else 0) = PA z 14 5
  simp only [PA, PB, GL_14_5]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_5, C2_14_5, C1_14_5, C0_14_5, GG_14_5, GL_14_5, LL_14_5, G_14_5, L_14_5, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_30 (z : ℝ) : Q z 38 30 = PA z 14 6 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (30 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 30)) z else 0) = PA z 14 6
  simp only [PA, PB, GL_14_6]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_6, C2_14_6, C1_14_6, C0_14_6, GG_14_6, GL_14_6, LL_14_6, G_14_6, L_14_6, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_31 (z : ℝ) : Q z 38 31 = PA z 14 7 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (31 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 31)) z else 0) = PA z 14 7
  simp only [PA, PB, GL_14_7]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_7, C2_14_7, C1_14_7, C0_14_7, GG_14_7, GL_14_7, LL_14_7, G_14_7, L_14_7, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_32 (z : ℝ) : Q z 38 32 = PA z 14 8 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (32 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 32)) z else 0) = PA z 14 8
  simp only [PA, PB, GL_14_8]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_8, C2_14_8, C1_14_8, C0_14_8, GG_14_8, GL_14_8, LL_14_8, G_14_8, L_14_8, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_33 (z : ℝ) : Q z 38 33 = PA z 14 9 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (33 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 33)) z else 0) = PA z 14 9
  simp only [PA, PB, GL_14_9]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_9, C2_14_9, C1_14_9, C0_14_9, GG_14_9, GL_14_9, LL_14_9, G_14_9, L_14_9, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_34 (z : ℝ) : Q z 38 34 = PA z 14 10 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (34 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 34)) z else 0) = PA z 14 10
  simp only [PA, PB, GL_14_10]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_10, C2_14_10, C1_14_10, C0_14_10, GG_14_10, GL_14_10, LL_14_10, G_14_10, L_14_10, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_35 (z : ℝ) : Q z 38 35 = PA z 14 11 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (35 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 35)) z else 0) = PA z 14 11
  simp only [PA, PB, GL_14_11]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_11, C2_14_11, C1_14_11, C0_14_11, GG_14_11, GL_14_11, LL_14_11, G_14_11, L_14_11, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_36 (z : ℝ) : Q z 38 36 = PA z 14 12 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (36 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 36)) z else 0) = PA z 14 12
  simp only [PA, PB, GL_14_12]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_12, C2_14_12, C1_14_12, C0_14_12, GG_14_12, GL_14_12, LL_14_12, G_14_12, L_14_12, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_37 (z : ℝ) : Q z 38 37 = PA z 14 13 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (37 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 37)) z else 0) = PA z 14 13
  simp only [PA, PB, GL_14_13]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_13, C2_14_13, C1_14_13, C0_14_13, GG_14_13, GL_14_13, LL_14_13, G_14_13, L_14_13, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_38 (z : ℝ) : Q z 38 38 = PA z 14 14 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (38 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 38)) z else 0) = PA z 14 14
  simp only [PA, PB, GL_14_14]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_14, C2_14_14, C1_14_14, C0_14_14, GG_14_14, GL_14_14, LL_14_14, G_14_14, L_14_14, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_39 (z : ℝ) : Q z 38 39 = PA z 14 15 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (39 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 39)) z else 0) = PA z 14 15
  simp only [PA, PB, GL_14_15]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_15, C2_14_15, C1_14_15, C0_14_15, GG_14_15, GL_14_15, LL_14_15, G_14_15, L_14_15, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_40 (z : ℝ) : Q z 38 40 = PA z 14 16 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (40 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 40)) z else 0) = PA z 14 16
  simp only [PA, PB, GL_14_16]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_16, C2_14_16, C1_14_16, C0_14_16, GG_14_16, GL_14_16, LL_14_16, G_14_16, L_14_16, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_41 (z : ℝ) : Q z 38 41 = PA z 14 17 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (41 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 41)) z else 0) = PA z 14 17
  simp only [PA, PB, GL_14_17]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_17, C2_14_17, C1_14_17, C0_14_17, GG_14_17, GL_14_17, LL_14_17, G_14_17, L_14_17, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_42 (z : ℝ) : Q z 38 42 = PA z 14 18 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (42 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 42)) z else 0) = PA z 14 18
  simp only [PA, PB, GL_14_18]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_18, C2_14_18, C1_14_18, C0_14_18, GG_14_18, GL_14_18, LL_14_18, G_14_18, L_14_18, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_43 (z : ℝ) : Q z 38 43 = PA z 14 19 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (43 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 43)) z else 0) = PA z 14 19
  simp only [PA, PB, GL_14_19]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_19, C2_14_19, C1_14_19, C0_14_19, GG_14_19, GL_14_19, LL_14_19, G_14_19, L_14_19, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_44 (z : ℝ) : Q z 38 44 = PA z 14 20 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (44 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 44)) z else 0) = PA z 14 20
  simp only [PA, PB, GL_14_20]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_20, C2_14_20, C1_14_20, C0_14_20, GG_14_20, GL_14_20, LL_14_20, G_14_20, L_14_20, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_45 (z : ℝ) : Q z 38 45 = PA z 14 21 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (45 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 45)) z else 0) = PA z 14 21
  simp only [PA, PB, GL_14_21]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_21, C2_14_21, C1_14_21, C0_14_21, GG_14_21, GL_14_21, LL_14_21, G_14_21, L_14_21, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_46 (z : ℝ) : Q z 38 46 = PA z 14 22 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (46 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 46)) z else 0) = PA z 14 22
  simp only [PA, PB, GL_14_22]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_22, C2_14_22, C1_14_22, C0_14_22, GG_14_22, GL_14_22, LL_14_22, G_14_22, L_14_22, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_38_47 (z : ℝ) : Q z 38 47 = PA z 14 23 := by
  change (∑ g : Fin 8, if (38 : ℕ) ∈ idx g ∧ (47 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 38) ((idx g).idxOf 47)) z else 0) = PA z 14 23
  simp only [PA, PB, GL_14_23]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_14_23, C2_14_23, C1_14_23, C0_14_23, GG_14_23, GL_14_23, LL_14_23, G_14_23, L_14_23, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_row_38 (z : ℝ) (j : Fin 48) : Q z 38 j = if j.val < 24 then PB z 14 ⟨j.val % 24, by omega⟩ else PA z 14 ⟨j.val % 24, by omega⟩ := by
  fin_cases j
  · exact Q_38_0 z
  · exact Q_38_1 z
  · exact Q_38_2 z
  · exact Q_38_3 z
  · exact Q_38_4 z
  · exact Q_38_5 z
  · exact Q_38_6 z
  · exact Q_38_7 z
  · exact Q_38_8 z
  · exact Q_38_9 z
  · exact Q_38_10 z
  · exact Q_38_11 z
  · exact Q_38_12 z
  · exact Q_38_13 z
  · exact Q_38_14 z
  · exact Q_38_15 z
  · exact Q_38_16 z
  · exact Q_38_17 z
  · exact Q_38_18 z
  · exact Q_38_19 z
  · exact Q_38_20 z
  · exact Q_38_21 z
  · exact Q_38_22 z
  · exact Q_38_23 z
  · exact Q_38_24 z
  · exact Q_38_25 z
  · exact Q_38_26 z
  · exact Q_38_27 z
  · exact Q_38_28 z
  · exact Q_38_29 z
  · exact Q_38_30 z
  · exact Q_38_31 z
  · exact Q_38_32 z
  · exact Q_38_33 z
  · exact Q_38_34 z
  · exact Q_38_35 z
  · exact Q_38_36 z
  · exact Q_38_37 z
  · exact Q_38_38 z
  · exact Q_38_39 z
  · exact Q_38_40 z
  · exact Q_38_41 z
  · exact Q_38_42 z
  · exact Q_38_43 z
  · exact Q_38_44 z
  · exact Q_38_45 z
  · exact Q_38_46 z
  · exact Q_38_47 z
theorem Q_15_0 (z : ℝ) : Q z 15 0 = PA z 15 0 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (0 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 0)) z else 0) = PA z 15 0
  simp only [PA, PB, GL_15_0]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_0, C2_15_0, C1_15_0, C0_15_0, GG_15_0, GL_15_0, LL_15_0, G_15_0, L_15_0, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_1 (z : ℝ) : Q z 15 1 = PA z 15 1 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (1 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 1)) z else 0) = PA z 15 1
  simp only [PA, PB, GL_15_1]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_1, C2_15_1, C1_15_1, C0_15_1, GG_15_1, GL_15_1, LL_15_1, G_15_1, L_15_1, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_2 (z : ℝ) : Q z 15 2 = PA z 15 2 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (2 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 2)) z else 0) = PA z 15 2
  simp only [PA, PB, GL_15_2]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_2, C2_15_2, C1_15_2, C0_15_2, GG_15_2, GL_15_2, LL_15_2, G_15_2, L_15_2, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_3 (z : ℝ) : Q z 15 3 = PA z 15 3 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (3 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 3)) z else 0) = PA z 15 3
  simp only [PA, PB, GL_15_3]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_3, C2_15_3, C1_15_3, C0_15_3, GG_15_3, GL_15_3, LL_15_3, G_15_3, L_15_3, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_4 (z : ℝ) : Q z 15 4 = PA z 15 4 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (4 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 4)) z else 0) = PA z 15 4
  simp only [PA, PB, GL_15_4]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_4, C2_15_4, C1_15_4, C0_15_4, GG_15_4, GL_15_4, LL_15_4, G_15_4, L_15_4, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_5 (z : ℝ) : Q z 15 5 = PA z 15 5 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (5 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 5)) z else 0) = PA z 15 5
  simp only [PA, PB, GL_15_5]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_5, C2_15_5, C1_15_5, C0_15_5, GG_15_5, GL_15_5, LL_15_5, G_15_5, L_15_5, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_6 (z : ℝ) : Q z 15 6 = PA z 15 6 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (6 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 6)) z else 0) = PA z 15 6
  simp only [PA, PB, GL_15_6]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_6, C2_15_6, C1_15_6, C0_15_6, GG_15_6, GL_15_6, LL_15_6, G_15_6, L_15_6, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_7 (z : ℝ) : Q z 15 7 = PA z 15 7 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (7 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 7)) z else 0) = PA z 15 7
  simp only [PA, PB, GL_15_7]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_7, C2_15_7, C1_15_7, C0_15_7, GG_15_7, GL_15_7, LL_15_7, G_15_7, L_15_7, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_8 (z : ℝ) : Q z 15 8 = PA z 15 8 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (8 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 8)) z else 0) = PA z 15 8
  simp only [PA, PB, GL_15_8]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_8, C2_15_8, C1_15_8, C0_15_8, GG_15_8, GL_15_8, LL_15_8, G_15_8, L_15_8, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_9 (z : ℝ) : Q z 15 9 = PA z 15 9 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (9 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 9)) z else 0) = PA z 15 9
  simp only [PA, PB, GL_15_9]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_9, C2_15_9, C1_15_9, C0_15_9, GG_15_9, GL_15_9, LL_15_9, G_15_9, L_15_9, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_10 (z : ℝ) : Q z 15 10 = PA z 15 10 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (10 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 10)) z else 0) = PA z 15 10
  simp only [PA, PB, GL_15_10]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_10, C2_15_10, C1_15_10, C0_15_10, GG_15_10, GL_15_10, LL_15_10, G_15_10, L_15_10, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_11 (z : ℝ) : Q z 15 11 = PA z 15 11 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (11 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 11)) z else 0) = PA z 15 11
  simp only [PA, PB, GL_15_11]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_11, C2_15_11, C1_15_11, C0_15_11, GG_15_11, GL_15_11, LL_15_11, G_15_11, L_15_11, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_12 (z : ℝ) : Q z 15 12 = PA z 15 12 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (12 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 12)) z else 0) = PA z 15 12
  simp only [PA, PB, GL_15_12]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_12, C2_15_12, C1_15_12, C0_15_12, GG_15_12, GL_15_12, LL_15_12, G_15_12, L_15_12, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_13 (z : ℝ) : Q z 15 13 = PA z 15 13 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (13 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 13)) z else 0) = PA z 15 13
  simp only [PA, PB, GL_15_13]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_13, C2_15_13, C1_15_13, C0_15_13, GG_15_13, GL_15_13, LL_15_13, G_15_13, L_15_13, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_14 (z : ℝ) : Q z 15 14 = PA z 15 14 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (14 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 14)) z else 0) = PA z 15 14
  simp only [PA, PB, GL_15_14]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_14, C2_15_14, C1_15_14, C0_15_14, GG_15_14, GL_15_14, LL_15_14, G_15_14, L_15_14, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_15 (z : ℝ) : Q z 15 15 = PA z 15 15 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (15 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 15)) z else 0) = PA z 15 15
  simp only [PA, PB, GL_15_15]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_15, C2_15_15, C1_15_15, C0_15_15, GG_15_15, GL_15_15, LL_15_15, G_15_15, L_15_15, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_16 (z : ℝ) : Q z 15 16 = PA z 15 16 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (16 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 16)) z else 0) = PA z 15 16
  simp only [PA, PB, GL_15_16]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_16, C2_15_16, C1_15_16, C0_15_16, GG_15_16, GL_15_16, LL_15_16, G_15_16, L_15_16, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_17 (z : ℝ) : Q z 15 17 = PA z 15 17 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (17 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 17)) z else 0) = PA z 15 17
  simp only [PA, PB, GL_15_17]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_17, C2_15_17, C1_15_17, C0_15_17, GG_15_17, GL_15_17, LL_15_17, G_15_17, L_15_17, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_18 (z : ℝ) : Q z 15 18 = PA z 15 18 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (18 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 18)) z else 0) = PA z 15 18
  simp only [PA, PB, GL_15_18]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_18, C2_15_18, C1_15_18, C0_15_18, GG_15_18, GL_15_18, LL_15_18, G_15_18, L_15_18, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_19 (z : ℝ) : Q z 15 19 = PA z 15 19 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (19 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 19)) z else 0) = PA z 15 19
  simp only [PA, PB, GL_15_19]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_19, C2_15_19, C1_15_19, C0_15_19, GG_15_19, GL_15_19, LL_15_19, G_15_19, L_15_19, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_20 (z : ℝ) : Q z 15 20 = PA z 15 20 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (20 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 20)) z else 0) = PA z 15 20
  simp only [PA, PB, GL_15_20]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_20, C2_15_20, C1_15_20, C0_15_20, GG_15_20, GL_15_20, LL_15_20, G_15_20, L_15_20, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_21 (z : ℝ) : Q z 15 21 = PA z 15 21 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (21 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 21)) z else 0) = PA z 15 21
  simp only [PA, PB, GL_15_21]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_21, C2_15_21, C1_15_21, C0_15_21, GG_15_21, GL_15_21, LL_15_21, G_15_21, L_15_21, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_22 (z : ℝ) : Q z 15 22 = PA z 15 22 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (22 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 22)) z else 0) = PA z 15 22
  simp only [PA, PB, GL_15_22]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_22, C2_15_22, C1_15_22, C0_15_22, GG_15_22, GL_15_22, LL_15_22, G_15_22, L_15_22, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_23 (z : ℝ) : Q z 15 23 = PA z 15 23 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (23 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 23)) z else 0) = PA z 15 23
  simp only [PA, PB, GL_15_23]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_23, C2_15_23, C1_15_23, C0_15_23, GG_15_23, GL_15_23, LL_15_23, G_15_23, L_15_23, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_24 (z : ℝ) : Q z 15 24 = -PB z 15 0 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (24 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 24)) z else 0) = -PB z 15 0
  simp only [PA, PB, GL_15_0]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_0, C2_15_0, C1_15_0, C0_15_0, GG_15_0, GL_15_0, LL_15_0, G_15_0, L_15_0, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_25 (z : ℝ) : Q z 15 25 = -PB z 15 1 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (25 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 25)) z else 0) = -PB z 15 1
  simp only [PA, PB, GL_15_1]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_1, C2_15_1, C1_15_1, C0_15_1, GG_15_1, GL_15_1, LL_15_1, G_15_1, L_15_1, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_26 (z : ℝ) : Q z 15 26 = -PB z 15 2 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (26 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 26)) z else 0) = -PB z 15 2
  simp only [PA, PB, GL_15_2]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_2, C2_15_2, C1_15_2, C0_15_2, GG_15_2, GL_15_2, LL_15_2, G_15_2, L_15_2, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_27 (z : ℝ) : Q z 15 27 = -PB z 15 3 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (27 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 27)) z else 0) = -PB z 15 3
  simp only [PA, PB, GL_15_3]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_3, C2_15_3, C1_15_3, C0_15_3, GG_15_3, GL_15_3, LL_15_3, G_15_3, L_15_3, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_28 (z : ℝ) : Q z 15 28 = -PB z 15 4 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (28 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 28)) z else 0) = -PB z 15 4
  simp only [PA, PB, GL_15_4]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_4, C2_15_4, C1_15_4, C0_15_4, GG_15_4, GL_15_4, LL_15_4, G_15_4, L_15_4, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_29 (z : ℝ) : Q z 15 29 = -PB z 15 5 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (29 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 29)) z else 0) = -PB z 15 5
  simp only [PA, PB, GL_15_5]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_5, C2_15_5, C1_15_5, C0_15_5, GG_15_5, GL_15_5, LL_15_5, G_15_5, L_15_5, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_30 (z : ℝ) : Q z 15 30 = -PB z 15 6 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (30 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 30)) z else 0) = -PB z 15 6
  simp only [PA, PB, GL_15_6]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_6, C2_15_6, C1_15_6, C0_15_6, GG_15_6, GL_15_6, LL_15_6, G_15_6, L_15_6, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_31 (z : ℝ) : Q z 15 31 = -PB z 15 7 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (31 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 31)) z else 0) = -PB z 15 7
  simp only [PA, PB, GL_15_7]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_7, C2_15_7, C1_15_7, C0_15_7, GG_15_7, GL_15_7, LL_15_7, G_15_7, L_15_7, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_32 (z : ℝ) : Q z 15 32 = -PB z 15 8 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (32 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 32)) z else 0) = -PB z 15 8
  simp only [PA, PB, GL_15_8]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_8, C2_15_8, C1_15_8, C0_15_8, GG_15_8, GL_15_8, LL_15_8, G_15_8, L_15_8, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_33 (z : ℝ) : Q z 15 33 = -PB z 15 9 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (33 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 33)) z else 0) = -PB z 15 9
  simp only [PA, PB, GL_15_9]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_9, C2_15_9, C1_15_9, C0_15_9, GG_15_9, GL_15_9, LL_15_9, G_15_9, L_15_9, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_34 (z : ℝ) : Q z 15 34 = -PB z 15 10 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (34 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 34)) z else 0) = -PB z 15 10
  simp only [PA, PB, GL_15_10]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_10, C2_15_10, C1_15_10, C0_15_10, GG_15_10, GL_15_10, LL_15_10, G_15_10, L_15_10, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_35 (z : ℝ) : Q z 15 35 = -PB z 15 11 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (35 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 35)) z else 0) = -PB z 15 11
  simp only [PA, PB, GL_15_11]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_11, C2_15_11, C1_15_11, C0_15_11, GG_15_11, GL_15_11, LL_15_11, G_15_11, L_15_11, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_36 (z : ℝ) : Q z 15 36 = -PB z 15 12 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (36 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 36)) z else 0) = -PB z 15 12
  simp only [PA, PB, GL_15_12]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_12, C2_15_12, C1_15_12, C0_15_12, GG_15_12, GL_15_12, LL_15_12, G_15_12, L_15_12, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_37 (z : ℝ) : Q z 15 37 = -PB z 15 13 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (37 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 37)) z else 0) = -PB z 15 13
  simp only [PA, PB, GL_15_13]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_13, C2_15_13, C1_15_13, C0_15_13, GG_15_13, GL_15_13, LL_15_13, G_15_13, L_15_13, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_38 (z : ℝ) : Q z 15 38 = -PB z 15 14 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (38 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 38)) z else 0) = -PB z 15 14
  simp only [PA, PB, GL_15_14]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_14, C2_15_14, C1_15_14, C0_15_14, GG_15_14, GL_15_14, LL_15_14, G_15_14, L_15_14, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_39 (z : ℝ) : Q z 15 39 = -PB z 15 15 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (39 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 39)) z else 0) = -PB z 15 15
  simp only [PA, PB, GL_15_15]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_15, C2_15_15, C1_15_15, C0_15_15, GG_15_15, GL_15_15, LL_15_15, G_15_15, L_15_15, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_40 (z : ℝ) : Q z 15 40 = -PB z 15 16 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (40 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 40)) z else 0) = -PB z 15 16
  simp only [PA, PB, GL_15_16]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_16, C2_15_16, C1_15_16, C0_15_16, GG_15_16, GL_15_16, LL_15_16, G_15_16, L_15_16, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_41 (z : ℝ) : Q z 15 41 = -PB z 15 17 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (41 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 41)) z else 0) = -PB z 15 17
  simp only [PA, PB, GL_15_17]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_17, C2_15_17, C1_15_17, C0_15_17, GG_15_17, GL_15_17, LL_15_17, G_15_17, L_15_17, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_42 (z : ℝ) : Q z 15 42 = -PB z 15 18 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (42 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 42)) z else 0) = -PB z 15 18
  simp only [PA, PB, GL_15_18]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_18, C2_15_18, C1_15_18, C0_15_18, GG_15_18, GL_15_18, LL_15_18, G_15_18, L_15_18, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_43 (z : ℝ) : Q z 15 43 = -PB z 15 19 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (43 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 43)) z else 0) = -PB z 15 19
  simp only [PA, PB, GL_15_19]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_19, C2_15_19, C1_15_19, C0_15_19, GG_15_19, GL_15_19, LL_15_19, G_15_19, L_15_19, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_44 (z : ℝ) : Q z 15 44 = -PB z 15 20 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (44 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 44)) z else 0) = -PB z 15 20
  simp only [PA, PB, GL_15_20]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_20, C2_15_20, C1_15_20, C0_15_20, GG_15_20, GL_15_20, LL_15_20, G_15_20, L_15_20, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_45 (z : ℝ) : Q z 15 45 = -PB z 15 21 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (45 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 45)) z else 0) = -PB z 15 21
  simp only [PA, PB, GL_15_21]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_21, C2_15_21, C1_15_21, C0_15_21, GG_15_21, GL_15_21, LL_15_21, G_15_21, L_15_21, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_46 (z : ℝ) : Q z 15 46 = -PB z 15 22 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (46 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 46)) z else 0) = -PB z 15 22
  simp only [PA, PB, GL_15_22]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_22, C2_15_22, C1_15_22, C0_15_22, GG_15_22, GL_15_22, LL_15_22, G_15_22, L_15_22, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_15_47 (z : ℝ) : Q z 15 47 = -PB z 15 23 := by
  change (∑ g : Fin 8, if (15 : ℕ) ∈ idx g ∧ (47 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 15) ((idx g).idxOf 47)) z else 0) = -PB z 15 23
  simp only [PA, PB, GL_15_23]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_23, C2_15_23, C1_15_23, C0_15_23, GG_15_23, GL_15_23, LL_15_23, G_15_23, L_15_23, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_row_15 (z : ℝ) (j : Fin 48) : Q z 15 j = if j.val < 24 then PA z 15 ⟨j.val % 24, by omega⟩ else -PB z 15 ⟨j.val % 24, by omega⟩ := by
  fin_cases j
  · exact Q_15_0 z
  · exact Q_15_1 z
  · exact Q_15_2 z
  · exact Q_15_3 z
  · exact Q_15_4 z
  · exact Q_15_5 z
  · exact Q_15_6 z
  · exact Q_15_7 z
  · exact Q_15_8 z
  · exact Q_15_9 z
  · exact Q_15_10 z
  · exact Q_15_11 z
  · exact Q_15_12 z
  · exact Q_15_13 z
  · exact Q_15_14 z
  · exact Q_15_15 z
  · exact Q_15_16 z
  · exact Q_15_17 z
  · exact Q_15_18 z
  · exact Q_15_19 z
  · exact Q_15_20 z
  · exact Q_15_21 z
  · exact Q_15_22 z
  · exact Q_15_23 z
  · exact Q_15_24 z
  · exact Q_15_25 z
  · exact Q_15_26 z
  · exact Q_15_27 z
  · exact Q_15_28 z
  · exact Q_15_29 z
  · exact Q_15_30 z
  · exact Q_15_31 z
  · exact Q_15_32 z
  · exact Q_15_33 z
  · exact Q_15_34 z
  · exact Q_15_35 z
  · exact Q_15_36 z
  · exact Q_15_37 z
  · exact Q_15_38 z
  · exact Q_15_39 z
  · exact Q_15_40 z
  · exact Q_15_41 z
  · exact Q_15_42 z
  · exact Q_15_43 z
  · exact Q_15_44 z
  · exact Q_15_45 z
  · exact Q_15_46 z
  · exact Q_15_47 z
theorem Q_39_0 (z : ℝ) : Q z 39 0 = PB z 15 0 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (0 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 0)) z else 0) = PB z 15 0
  simp only [PA, PB, GL_15_0]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_0, C2_15_0, C1_15_0, C0_15_0, GG_15_0, GL_15_0, LL_15_0, G_15_0, L_15_0, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_1 (z : ℝ) : Q z 39 1 = PB z 15 1 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (1 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 1)) z else 0) = PB z 15 1
  simp only [PA, PB, GL_15_1]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_1, C2_15_1, C1_15_1, C0_15_1, GG_15_1, GL_15_1, LL_15_1, G_15_1, L_15_1, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_2 (z : ℝ) : Q z 39 2 = PB z 15 2 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (2 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 2)) z else 0) = PB z 15 2
  simp only [PA, PB, GL_15_2]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_2, C2_15_2, C1_15_2, C0_15_2, GG_15_2, GL_15_2, LL_15_2, G_15_2, L_15_2, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_3 (z : ℝ) : Q z 39 3 = PB z 15 3 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (3 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 3)) z else 0) = PB z 15 3
  simp only [PA, PB, GL_15_3]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_3, C2_15_3, C1_15_3, C0_15_3, GG_15_3, GL_15_3, LL_15_3, G_15_3, L_15_3, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_4 (z : ℝ) : Q z 39 4 = PB z 15 4 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (4 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 4)) z else 0) = PB z 15 4
  simp only [PA, PB, GL_15_4]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_4, C2_15_4, C1_15_4, C0_15_4, GG_15_4, GL_15_4, LL_15_4, G_15_4, L_15_4, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_5 (z : ℝ) : Q z 39 5 = PB z 15 5 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (5 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 5)) z else 0) = PB z 15 5
  simp only [PA, PB, GL_15_5]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_5, C2_15_5, C1_15_5, C0_15_5, GG_15_5, GL_15_5, LL_15_5, G_15_5, L_15_5, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_6 (z : ℝ) : Q z 39 6 = PB z 15 6 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (6 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 6)) z else 0) = PB z 15 6
  simp only [PA, PB, GL_15_6]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_6, C2_15_6, C1_15_6, C0_15_6, GG_15_6, GL_15_6, LL_15_6, G_15_6, L_15_6, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_7 (z : ℝ) : Q z 39 7 = PB z 15 7 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (7 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 7)) z else 0) = PB z 15 7
  simp only [PA, PB, GL_15_7]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_7, C2_15_7, C1_15_7, C0_15_7, GG_15_7, GL_15_7, LL_15_7, G_15_7, L_15_7, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_8 (z : ℝ) : Q z 39 8 = PB z 15 8 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (8 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 8)) z else 0) = PB z 15 8
  simp only [PA, PB, GL_15_8]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_8, C2_15_8, C1_15_8, C0_15_8, GG_15_8, GL_15_8, LL_15_8, G_15_8, L_15_8, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_9 (z : ℝ) : Q z 39 9 = PB z 15 9 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (9 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 9)) z else 0) = PB z 15 9
  simp only [PA, PB, GL_15_9]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_9, C2_15_9, C1_15_9, C0_15_9, GG_15_9, GL_15_9, LL_15_9, G_15_9, L_15_9, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_10 (z : ℝ) : Q z 39 10 = PB z 15 10 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (10 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 10)) z else 0) = PB z 15 10
  simp only [PA, PB, GL_15_10]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_10, C2_15_10, C1_15_10, C0_15_10, GG_15_10, GL_15_10, LL_15_10, G_15_10, L_15_10, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_11 (z : ℝ) : Q z 39 11 = PB z 15 11 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (11 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 11)) z else 0) = PB z 15 11
  simp only [PA, PB, GL_15_11]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_11, C2_15_11, C1_15_11, C0_15_11, GG_15_11, GL_15_11, LL_15_11, G_15_11, L_15_11, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_12 (z : ℝ) : Q z 39 12 = PB z 15 12 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (12 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 12)) z else 0) = PB z 15 12
  simp only [PA, PB, GL_15_12]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_12, C2_15_12, C1_15_12, C0_15_12, GG_15_12, GL_15_12, LL_15_12, G_15_12, L_15_12, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_13 (z : ℝ) : Q z 39 13 = PB z 15 13 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (13 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 13)) z else 0) = PB z 15 13
  simp only [PA, PB, GL_15_13]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_13, C2_15_13, C1_15_13, C0_15_13, GG_15_13, GL_15_13, LL_15_13, G_15_13, L_15_13, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_14 (z : ℝ) : Q z 39 14 = PB z 15 14 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (14 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 14)) z else 0) = PB z 15 14
  simp only [PA, PB, GL_15_14]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_14, C2_15_14, C1_15_14, C0_15_14, GG_15_14, GL_15_14, LL_15_14, G_15_14, L_15_14, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_15 (z : ℝ) : Q z 39 15 = PB z 15 15 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (15 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 15)) z else 0) = PB z 15 15
  simp only [PA, PB, GL_15_15]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_15, C2_15_15, C1_15_15, C0_15_15, GG_15_15, GL_15_15, LL_15_15, G_15_15, L_15_15, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_16 (z : ℝ) : Q z 39 16 = PB z 15 16 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (16 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 16)) z else 0) = PB z 15 16
  simp only [PA, PB, GL_15_16]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_16, C2_15_16, C1_15_16, C0_15_16, GG_15_16, GL_15_16, LL_15_16, G_15_16, L_15_16, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_17 (z : ℝ) : Q z 39 17 = PB z 15 17 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (17 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 17)) z else 0) = PB z 15 17
  simp only [PA, PB, GL_15_17]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_17, C2_15_17, C1_15_17, C0_15_17, GG_15_17, GL_15_17, LL_15_17, G_15_17, L_15_17, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_18 (z : ℝ) : Q z 39 18 = PB z 15 18 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (18 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 18)) z else 0) = PB z 15 18
  simp only [PA, PB, GL_15_18]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_18, C2_15_18, C1_15_18, C0_15_18, GG_15_18, GL_15_18, LL_15_18, G_15_18, L_15_18, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_19 (z : ℝ) : Q z 39 19 = PB z 15 19 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (19 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 19)) z else 0) = PB z 15 19
  simp only [PA, PB, GL_15_19]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_19, C2_15_19, C1_15_19, C0_15_19, GG_15_19, GL_15_19, LL_15_19, G_15_19, L_15_19, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_20 (z : ℝ) : Q z 39 20 = PB z 15 20 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (20 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 20)) z else 0) = PB z 15 20
  simp only [PA, PB, GL_15_20]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_20, C2_15_20, C1_15_20, C0_15_20, GG_15_20, GL_15_20, LL_15_20, G_15_20, L_15_20, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_21 (z : ℝ) : Q z 39 21 = PB z 15 21 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (21 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 21)) z else 0) = PB z 15 21
  simp only [PA, PB, GL_15_21]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_21, C2_15_21, C1_15_21, C0_15_21, GG_15_21, GL_15_21, LL_15_21, G_15_21, L_15_21, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_22 (z : ℝ) : Q z 39 22 = PB z 15 22 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (22 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 22)) z else 0) = PB z 15 22
  simp only [PA, PB, GL_15_22]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_22, C2_15_22, C1_15_22, C0_15_22, GG_15_22, GL_15_22, LL_15_22, G_15_22, L_15_22, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_23 (z : ℝ) : Q z 39 23 = PB z 15 23 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (23 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 23)) z else 0) = PB z 15 23
  simp only [PA, PB, GL_15_23]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_23, C2_15_23, C1_15_23, C0_15_23, GG_15_23, GL_15_23, LL_15_23, G_15_23, L_15_23, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_24 (z : ℝ) : Q z 39 24 = PA z 15 0 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (24 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 24)) z else 0) = PA z 15 0
  simp only [PA, PB, GL_15_0]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_0, C2_15_0, C1_15_0, C0_15_0, GG_15_0, GL_15_0, LL_15_0, G_15_0, L_15_0, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_25 (z : ℝ) : Q z 39 25 = PA z 15 1 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (25 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 25)) z else 0) = PA z 15 1
  simp only [PA, PB, GL_15_1]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_1, C2_15_1, C1_15_1, C0_15_1, GG_15_1, GL_15_1, LL_15_1, G_15_1, L_15_1, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_26 (z : ℝ) : Q z 39 26 = PA z 15 2 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (26 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 26)) z else 0) = PA z 15 2
  simp only [PA, PB, GL_15_2]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_2, C2_15_2, C1_15_2, C0_15_2, GG_15_2, GL_15_2, LL_15_2, G_15_2, L_15_2, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_27 (z : ℝ) : Q z 39 27 = PA z 15 3 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (27 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 27)) z else 0) = PA z 15 3
  simp only [PA, PB, GL_15_3]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_3, C2_15_3, C1_15_3, C0_15_3, GG_15_3, GL_15_3, LL_15_3, G_15_3, L_15_3, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_28 (z : ℝ) : Q z 39 28 = PA z 15 4 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (28 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 28)) z else 0) = PA z 15 4
  simp only [PA, PB, GL_15_4]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_4, C2_15_4, C1_15_4, C0_15_4, GG_15_4, GL_15_4, LL_15_4, G_15_4, L_15_4, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_29 (z : ℝ) : Q z 39 29 = PA z 15 5 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (29 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 29)) z else 0) = PA z 15 5
  simp only [PA, PB, GL_15_5]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_5, C2_15_5, C1_15_5, C0_15_5, GG_15_5, GL_15_5, LL_15_5, G_15_5, L_15_5, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_30 (z : ℝ) : Q z 39 30 = PA z 15 6 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (30 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 30)) z else 0) = PA z 15 6
  simp only [PA, PB, GL_15_6]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_6, C2_15_6, C1_15_6, C0_15_6, GG_15_6, GL_15_6, LL_15_6, G_15_6, L_15_6, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_31 (z : ℝ) : Q z 39 31 = PA z 15 7 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (31 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 31)) z else 0) = PA z 15 7
  simp only [PA, PB, GL_15_7]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_7, C2_15_7, C1_15_7, C0_15_7, GG_15_7, GL_15_7, LL_15_7, G_15_7, L_15_7, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_32 (z : ℝ) : Q z 39 32 = PA z 15 8 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (32 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 32)) z else 0) = PA z 15 8
  simp only [PA, PB, GL_15_8]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_8, C2_15_8, C1_15_8, C0_15_8, GG_15_8, GL_15_8, LL_15_8, G_15_8, L_15_8, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_33 (z : ℝ) : Q z 39 33 = PA z 15 9 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (33 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 33)) z else 0) = PA z 15 9
  simp only [PA, PB, GL_15_9]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_9, C2_15_9, C1_15_9, C0_15_9, GG_15_9, GL_15_9, LL_15_9, G_15_9, L_15_9, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_34 (z : ℝ) : Q z 39 34 = PA z 15 10 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (34 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 34)) z else 0) = PA z 15 10
  simp only [PA, PB, GL_15_10]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_10, C2_15_10, C1_15_10, C0_15_10, GG_15_10, GL_15_10, LL_15_10, G_15_10, L_15_10, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_35 (z : ℝ) : Q z 39 35 = PA z 15 11 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (35 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 35)) z else 0) = PA z 15 11
  simp only [PA, PB, GL_15_11]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_11, C2_15_11, C1_15_11, C0_15_11, GG_15_11, GL_15_11, LL_15_11, G_15_11, L_15_11, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_36 (z : ℝ) : Q z 39 36 = PA z 15 12 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (36 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 36)) z else 0) = PA z 15 12
  simp only [PA, PB, GL_15_12]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_12, C2_15_12, C1_15_12, C0_15_12, GG_15_12, GL_15_12, LL_15_12, G_15_12, L_15_12, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_37 (z : ℝ) : Q z 39 37 = PA z 15 13 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (37 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 37)) z else 0) = PA z 15 13
  simp only [PA, PB, GL_15_13]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_13, C2_15_13, C1_15_13, C0_15_13, GG_15_13, GL_15_13, LL_15_13, G_15_13, L_15_13, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_38 (z : ℝ) : Q z 39 38 = PA z 15 14 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (38 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 38)) z else 0) = PA z 15 14
  simp only [PA, PB, GL_15_14]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_14, C2_15_14, C1_15_14, C0_15_14, GG_15_14, GL_15_14, LL_15_14, G_15_14, L_15_14, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_39 (z : ℝ) : Q z 39 39 = PA z 15 15 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (39 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 39)) z else 0) = PA z 15 15
  simp only [PA, PB, GL_15_15]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_15, C2_15_15, C1_15_15, C0_15_15, GG_15_15, GL_15_15, LL_15_15, G_15_15, L_15_15, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_40 (z : ℝ) : Q z 39 40 = PA z 15 16 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (40 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 40)) z else 0) = PA z 15 16
  simp only [PA, PB, GL_15_16]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_16, C2_15_16, C1_15_16, C0_15_16, GG_15_16, GL_15_16, LL_15_16, G_15_16, L_15_16, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_41 (z : ℝ) : Q z 39 41 = PA z 15 17 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (41 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 41)) z else 0) = PA z 15 17
  simp only [PA, PB, GL_15_17]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_17, C2_15_17, C1_15_17, C0_15_17, GG_15_17, GL_15_17, LL_15_17, G_15_17, L_15_17, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_42 (z : ℝ) : Q z 39 42 = PA z 15 18 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (42 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 42)) z else 0) = PA z 15 18
  simp only [PA, PB, GL_15_18]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_18, C2_15_18, C1_15_18, C0_15_18, GG_15_18, GL_15_18, LL_15_18, G_15_18, L_15_18, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_43 (z : ℝ) : Q z 39 43 = PA z 15 19 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (43 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 43)) z else 0) = PA z 15 19
  simp only [PA, PB, GL_15_19]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_19, C2_15_19, C1_15_19, C0_15_19, GG_15_19, GL_15_19, LL_15_19, G_15_19, L_15_19, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_44 (z : ℝ) : Q z 39 44 = PA z 15 20 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (44 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 44)) z else 0) = PA z 15 20
  simp only [PA, PB, GL_15_20]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_20, C2_15_20, C1_15_20, C0_15_20, GG_15_20, GL_15_20, LL_15_20, G_15_20, L_15_20, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_45 (z : ℝ) : Q z 39 45 = PA z 15 21 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (45 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 45)) z else 0) = PA z 15 21
  simp only [PA, PB, GL_15_21]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_21, C2_15_21, C1_15_21, C0_15_21, GG_15_21, GL_15_21, LL_15_21, G_15_21, L_15_21, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_46 (z : ℝ) : Q z 39 46 = PA z 15 22 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (46 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 46)) z else 0) = PA z 15 22
  simp only [PA, PB, GL_15_22]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_22, C2_15_22, C1_15_22, C0_15_22, GG_15_22, GL_15_22, LL_15_22, G_15_22, L_15_22, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_39_47 (z : ℝ) : Q z 39 47 = PA z 15 23 := by
  change (∑ g : Fin 8, if (39 : ℕ) ∈ idx g ∧ (47 : ℕ) ∈ idx g then B557.pev (B557.pget (tab g) ((idx g).idxOf 39) ((idx g).idxOf 47)) z else 0) = PA z 15 23
  simp only [PA, PB, GL_15_23]
  simp +decide [idx, tab, Fin.sum_univ_succ, B557.pget, B557.dz, B557.pev, B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7, PA, PB, scale, d, b, k, C4_15_23, C2_15_23, C1_15_23, C0_15_23, GG_15_23, GL_15_23, LL_15_23, G_15_23, L_15_23, Matrix.one_apply]
  <;> norm_num <;> ring
theorem Q_row_39 (z : ℝ) (j : Fin 48) : Q z 39 j = if j.val < 24 then PB z 15 ⟨j.val % 24, by omega⟩ else PA z 15 ⟨j.val % 24, by omega⟩ := by
  fin_cases j
  · exact Q_39_0 z
  · exact Q_39_1 z
  · exact Q_39_2 z
  · exact Q_39_3 z
  · exact Q_39_4 z
  · exact Q_39_5 z
  · exact Q_39_6 z
  · exact Q_39_7 z
  · exact Q_39_8 z
  · exact Q_39_9 z
  · exact Q_39_10 z
  · exact Q_39_11 z
  · exact Q_39_12 z
  · exact Q_39_13 z
  · exact Q_39_14 z
  · exact Q_39_15 z
  · exact Q_39_16 z
  · exact Q_39_17 z
  · exact Q_39_18 z
  · exact Q_39_19 z
  · exact Q_39_20 z
  · exact Q_39_21 z
  · exact Q_39_22 z
  · exact Q_39_23 z
  · exact Q_39_24 z
  · exact Q_39_25 z
  · exact Q_39_26 z
  · exact Q_39_27 z
  · exact Q_39_28 z
  · exact Q_39_29 z
  · exact Q_39_30 z
  · exact Q_39_31 z
  · exact Q_39_32 z
  · exact Q_39_33 z
  · exact Q_39_34 z
  · exact Q_39_35 z
  · exact Q_39_36 z
  · exact Q_39_37 z
  · exact Q_39_38 z
  · exact Q_39_39 z
  · exact Q_39_40 z
  · exact Q_39_41 z
  · exact Q_39_42 z
  · exact Q_39_43 z
  · exact Q_39_44 z
  · exact Q_39_45 z
  · exact Q_39_46 z
  · exact Q_39_47 z
end CPhysLow074Mode2Rows14_15Clearing240
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows14_15Clearing240
theorem literal_low074_mode_2_row_14
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 14 ∨ i.val = 38) :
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
  intro idx tab Q h Fn Mn E Er
  change CPhysLow074Mode2Rows14_15Clearing240.Q z i j = scale z * CPhysLow074Mode2Rows14_15Clearing240.Er (2 * z / d z) i j
  rcases hi with hi | hi
  · have he : i = (14 : Fin (24 + 24)) := Fin.ext hi
    subst i
    fin_cases j
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 0 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 0).re)
      rw [Q_14_0, E_re]
      exact (scale_A z hz0 hz1 14 0).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 1 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 1).re)
      rw [Q_14_1, E_re]
      exact (scale_A z hz0 hz1 14 1).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 2 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 2).re)
      rw [Q_14_2, E_re]
      exact (scale_A z hz0 hz1 14 2).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 3 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 3).re)
      rw [Q_14_3, E_re]
      exact (scale_A z hz0 hz1 14 3).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 4 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 4).re)
      rw [Q_14_4, E_re]
      exact (scale_A z hz0 hz1 14 4).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 5 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 5).re)
      rw [Q_14_5, E_re]
      exact (scale_A z hz0 hz1 14 5).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 6 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 6).re)
      rw [Q_14_6, E_re]
      exact (scale_A z hz0 hz1 14 6).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 7 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 7).re)
      rw [Q_14_7, E_re]
      exact (scale_A z hz0 hz1 14 7).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 8 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 8).re)
      rw [Q_14_8, E_re]
      exact (scale_A z hz0 hz1 14 8).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 9 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 9).re)
      rw [Q_14_9, E_re]
      exact (scale_A z hz0 hz1 14 9).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 10 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 10).re)
      rw [Q_14_10, E_re]
      exact (scale_A z hz0 hz1 14 10).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 11 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 11).re)
      rw [Q_14_11, E_re]
      exact (scale_A z hz0 hz1 14 11).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 12 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 12).re)
      rw [Q_14_12, E_re]
      exact (scale_A z hz0 hz1 14 12).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 13 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 13).re)
      rw [Q_14_13, E_re]
      exact (scale_A z hz0 hz1 14 13).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 14 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 14).re)
      rw [Q_14_14, E_re]
      exact (scale_A z hz0 hz1 14 14).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 15 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 15).re)
      rw [Q_14_15, E_re]
      exact (scale_A z hz0 hz1 14 15).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 16 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 16).re)
      rw [Q_14_16, E_re]
      exact (scale_A z hz0 hz1 14 16).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 17 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 17).re)
      rw [Q_14_17, E_re]
      exact (scale_A z hz0 hz1 14 17).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 18 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 18).re)
      rw [Q_14_18, E_re]
      exact (scale_A z hz0 hz1 14 18).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 19 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 19).re)
      rw [Q_14_19, E_re]
      exact (scale_A z hz0 hz1 14 19).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 20 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 20).re)
      rw [Q_14_20, E_re]
      exact (scale_A z hz0 hz1 14 20).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 21 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 21).re)
      rw [Q_14_21, E_re]
      exact (scale_A z hz0 hz1 14 21).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 22 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 22).re)
      rw [Q_14_22, E_re]
      exact (scale_A z hz0 hz1 14 22).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 23 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 23).re)
      rw [Q_14_23, E_re]
      exact (scale_A z hz0 hz1 14 23).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 24 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 0).im)
      rw [Q_14_24, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 0).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 25 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 1).im)
      rw [Q_14_25, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 1).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 26 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 2).im)
      rw [Q_14_26, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 2).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 27 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 3).im)
      rw [Q_14_27, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 3).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 28 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 4).im)
      rw [Q_14_28, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 4).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 29 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 5).im)
      rw [Q_14_29, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 5).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 30 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 6).im)
      rw [Q_14_30, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 6).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 31 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 7).im)
      rw [Q_14_31, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 7).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 32 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 8).im)
      rw [Q_14_32, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 8).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 33 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 9).im)
      rw [Q_14_33, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 9).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 34 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 10).im)
      rw [Q_14_34, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 10).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 35 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 11).im)
      rw [Q_14_35, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 11).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 36 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 12).im)
      rw [Q_14_36, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 12).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 37 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 13).im)
      rw [Q_14_37, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 13).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 38 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 14).im)
      rw [Q_14_38, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 14).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 39 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 15).im)
      rw [Q_14_39, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 15).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 40 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 16).im)
      rw [Q_14_40, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 16).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 41 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 17).im)
      rw [Q_14_41, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 17).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 42 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 18).im)
      rw [Q_14_42, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 18).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 43 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 19).im)
      rw [Q_14_43, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 19).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 44 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 20).im)
      rw [Q_14_44, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 20).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 45 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 21).im)
      rw [Q_14_45, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 21).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 46 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 22).im)
      rw [Q_14_46, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 22).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 14 47 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 23).im)
      rw [Q_14_47, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 14 23).symm
  · have he : i = (38 : Fin (24 + 24)) := Fin.ext hi
    subst i
    fin_cases j
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 0 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 0).im)
      rw [Q_38_0, E_im]
      exact (scale_B z hz0 hz1 14 0).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 1 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 1).im)
      rw [Q_38_1, E_im]
      exact (scale_B z hz0 hz1 14 1).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 2 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 2).im)
      rw [Q_38_2, E_im]
      exact (scale_B z hz0 hz1 14 2).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 3 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 3).im)
      rw [Q_38_3, E_im]
      exact (scale_B z hz0 hz1 14 3).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 4 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 4).im)
      rw [Q_38_4, E_im]
      exact (scale_B z hz0 hz1 14 4).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 5 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 5).im)
      rw [Q_38_5, E_im]
      exact (scale_B z hz0 hz1 14 5).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 6 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 6).im)
      rw [Q_38_6, E_im]
      exact (scale_B z hz0 hz1 14 6).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 7 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 7).im)
      rw [Q_38_7, E_im]
      exact (scale_B z hz0 hz1 14 7).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 8 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 8).im)
      rw [Q_38_8, E_im]
      exact (scale_B z hz0 hz1 14 8).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 9 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 9).im)
      rw [Q_38_9, E_im]
      exact (scale_B z hz0 hz1 14 9).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 10 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 10).im)
      rw [Q_38_10, E_im]
      exact (scale_B z hz0 hz1 14 10).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 11 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 11).im)
      rw [Q_38_11, E_im]
      exact (scale_B z hz0 hz1 14 11).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 12 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 12).im)
      rw [Q_38_12, E_im]
      exact (scale_B z hz0 hz1 14 12).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 13 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 13).im)
      rw [Q_38_13, E_im]
      exact (scale_B z hz0 hz1 14 13).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 14 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 14).im)
      rw [Q_38_14, E_im]
      exact (scale_B z hz0 hz1 14 14).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 15 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 15).im)
      rw [Q_38_15, E_im]
      exact (scale_B z hz0 hz1 14 15).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 16 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 16).im)
      rw [Q_38_16, E_im]
      exact (scale_B z hz0 hz1 14 16).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 17 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 17).im)
      rw [Q_38_17, E_im]
      exact (scale_B z hz0 hz1 14 17).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 18 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 18).im)
      rw [Q_38_18, E_im]
      exact (scale_B z hz0 hz1 14 18).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 19 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 19).im)
      rw [Q_38_19, E_im]
      exact (scale_B z hz0 hz1 14 19).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 20 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 20).im)
      rw [Q_38_20, E_im]
      exact (scale_B z hz0 hz1 14 20).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 21 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 21).im)
      rw [Q_38_21, E_im]
      exact (scale_B z hz0 hz1 14 21).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 22 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 22).im)
      rw [Q_38_22, E_im]
      exact (scale_B z hz0 hz1 14 22).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 23 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 23).im)
      rw [Q_38_23, E_im]
      exact (scale_B z hz0 hz1 14 23).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 24 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 0).re)
      rw [Q_38_24, E_re]
      exact (scale_A z hz0 hz1 14 0).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 25 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 1).re)
      rw [Q_38_25, E_re]
      exact (scale_A z hz0 hz1 14 1).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 26 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 2).re)
      rw [Q_38_26, E_re]
      exact (scale_A z hz0 hz1 14 2).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 27 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 3).re)
      rw [Q_38_27, E_re]
      exact (scale_A z hz0 hz1 14 3).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 28 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 4).re)
      rw [Q_38_28, E_re]
      exact (scale_A z hz0 hz1 14 4).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 29 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 5).re)
      rw [Q_38_29, E_re]
      exact (scale_A z hz0 hz1 14 5).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 30 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 6).re)
      rw [Q_38_30, E_re]
      exact (scale_A z hz0 hz1 14 6).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 31 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 7).re)
      rw [Q_38_31, E_re]
      exact (scale_A z hz0 hz1 14 7).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 32 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 8).re)
      rw [Q_38_32, E_re]
      exact (scale_A z hz0 hz1 14 8).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 33 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 9).re)
      rw [Q_38_33, E_re]
      exact (scale_A z hz0 hz1 14 9).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 34 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 10).re)
      rw [Q_38_34, E_re]
      exact (scale_A z hz0 hz1 14 10).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 35 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 11).re)
      rw [Q_38_35, E_re]
      exact (scale_A z hz0 hz1 14 11).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 36 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 12).re)
      rw [Q_38_36, E_re]
      exact (scale_A z hz0 hz1 14 12).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 37 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 13).re)
      rw [Q_38_37, E_re]
      exact (scale_A z hz0 hz1 14 13).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 38 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 14).re)
      rw [Q_38_38, E_re]
      exact (scale_A z hz0 hz1 14 14).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 39 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 15).re)
      rw [Q_38_39, E_re]
      exact (scale_A z hz0 hz1 14 15).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 40 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 16).re)
      rw [Q_38_40, E_re]
      exact (scale_A z hz0 hz1 14 16).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 41 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 17).re)
      rw [Q_38_41, E_re]
      exact (scale_A z hz0 hz1 14 17).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 42 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 18).re)
      rw [Q_38_42, E_re]
      exact (scale_A z hz0 hz1 14 18).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 43 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 19).re)
      rw [Q_38_43, E_re]
      exact (scale_A z hz0 hz1 14 19).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 44 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 20).re)
      rw [Q_38_44, E_re]
      exact (scale_A z hz0 hz1 14 20).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 45 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 21).re)
      rw [Q_38_45, E_re]
      exact (scale_A z hz0 hz1 14 21).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 46 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 22).re)
      rw [Q_38_46, E_re]
      exact (scale_A z hz0 hz1 14 22).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 38 47 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 14 23).re)
      rw [Q_38_47, E_re]
      exact (scale_A z hz0 hz1 14 23).symm

theorem literal_low074_mode_2_row_15
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 15 ∨ i.val = 39) :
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
  intro idx tab Q h Fn Mn E Er
  change CPhysLow074Mode2Rows14_15Clearing240.Q z i j = scale z * CPhysLow074Mode2Rows14_15Clearing240.Er (2 * z / d z) i j
  rcases hi with hi | hi
  · have he : i = (15 : Fin (24 + 24)) := Fin.ext hi
    subst i
    fin_cases j
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 0 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 0).re)
      rw [Q_15_0, E_re]
      exact (scale_A z hz0 hz1 15 0).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 1 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 1).re)
      rw [Q_15_1, E_re]
      exact (scale_A z hz0 hz1 15 1).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 2 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 2).re)
      rw [Q_15_2, E_re]
      exact (scale_A z hz0 hz1 15 2).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 3 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 3).re)
      rw [Q_15_3, E_re]
      exact (scale_A z hz0 hz1 15 3).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 4 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 4).re)
      rw [Q_15_4, E_re]
      exact (scale_A z hz0 hz1 15 4).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 5 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 5).re)
      rw [Q_15_5, E_re]
      exact (scale_A z hz0 hz1 15 5).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 6 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 6).re)
      rw [Q_15_6, E_re]
      exact (scale_A z hz0 hz1 15 6).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 7 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 7).re)
      rw [Q_15_7, E_re]
      exact (scale_A z hz0 hz1 15 7).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 8 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 8).re)
      rw [Q_15_8, E_re]
      exact (scale_A z hz0 hz1 15 8).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 9 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 9).re)
      rw [Q_15_9, E_re]
      exact (scale_A z hz0 hz1 15 9).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 10 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 10).re)
      rw [Q_15_10, E_re]
      exact (scale_A z hz0 hz1 15 10).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 11 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 11).re)
      rw [Q_15_11, E_re]
      exact (scale_A z hz0 hz1 15 11).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 12 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 12).re)
      rw [Q_15_12, E_re]
      exact (scale_A z hz0 hz1 15 12).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 13 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 13).re)
      rw [Q_15_13, E_re]
      exact (scale_A z hz0 hz1 15 13).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 14 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 14).re)
      rw [Q_15_14, E_re]
      exact (scale_A z hz0 hz1 15 14).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 15 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 15).re)
      rw [Q_15_15, E_re]
      exact (scale_A z hz0 hz1 15 15).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 16 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 16).re)
      rw [Q_15_16, E_re]
      exact (scale_A z hz0 hz1 15 16).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 17 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 17).re)
      rw [Q_15_17, E_re]
      exact (scale_A z hz0 hz1 15 17).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 18 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 18).re)
      rw [Q_15_18, E_re]
      exact (scale_A z hz0 hz1 15 18).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 19 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 19).re)
      rw [Q_15_19, E_re]
      exact (scale_A z hz0 hz1 15 19).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 20 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 20).re)
      rw [Q_15_20, E_re]
      exact (scale_A z hz0 hz1 15 20).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 21 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 21).re)
      rw [Q_15_21, E_re]
      exact (scale_A z hz0 hz1 15 21).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 22 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 22).re)
      rw [Q_15_22, E_re]
      exact (scale_A z hz0 hz1 15 22).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 23 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 23).re)
      rw [Q_15_23, E_re]
      exact (scale_A z hz0 hz1 15 23).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 24 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 0).im)
      rw [Q_15_24, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 0).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 25 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 1).im)
      rw [Q_15_25, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 1).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 26 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 2).im)
      rw [Q_15_26, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 2).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 27 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 3).im)
      rw [Q_15_27, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 3).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 28 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 4).im)
      rw [Q_15_28, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 4).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 29 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 5).im)
      rw [Q_15_29, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 5).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 30 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 6).im)
      rw [Q_15_30, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 6).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 31 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 7).im)
      rw [Q_15_31, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 7).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 32 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 8).im)
      rw [Q_15_32, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 8).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 33 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 9).im)
      rw [Q_15_33, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 9).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 34 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 10).im)
      rw [Q_15_34, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 10).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 35 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 11).im)
      rw [Q_15_35, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 11).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 36 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 12).im)
      rw [Q_15_36, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 12).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 37 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 13).im)
      rw [Q_15_37, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 13).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 38 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 14).im)
      rw [Q_15_38, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 14).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 39 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 15).im)
      rw [Q_15_39, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 15).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 40 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 16).im)
      rw [Q_15_40, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 16).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 41 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 17).im)
      rw [Q_15_41, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 17).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 42 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 18).im)
      rw [Q_15_42, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 18).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 43 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 19).im)
      rw [Q_15_43, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 19).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 44 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 20).im)
      rw [Q_15_44, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 20).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 45 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 21).im)
      rw [Q_15_45, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 21).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 46 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 22).im)
      rw [Q_15_46, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 22).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 15 47 = scale z * (-(CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 23).im)
      rw [Q_15_47, E_im]
      simpa only [mul_neg] using congrArg Neg.neg (scale_B z hz0 hz1 15 23).symm
  · have he : i = (39 : Fin (24 + 24)) := Fin.ext hi
    subst i
    fin_cases j
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 0 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 0).im)
      rw [Q_39_0, E_im]
      exact (scale_B z hz0 hz1 15 0).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 1 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 1).im)
      rw [Q_39_1, E_im]
      exact (scale_B z hz0 hz1 15 1).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 2 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 2).im)
      rw [Q_39_2, E_im]
      exact (scale_B z hz0 hz1 15 2).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 3 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 3).im)
      rw [Q_39_3, E_im]
      exact (scale_B z hz0 hz1 15 3).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 4 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 4).im)
      rw [Q_39_4, E_im]
      exact (scale_B z hz0 hz1 15 4).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 5 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 5).im)
      rw [Q_39_5, E_im]
      exact (scale_B z hz0 hz1 15 5).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 6 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 6).im)
      rw [Q_39_6, E_im]
      exact (scale_B z hz0 hz1 15 6).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 7 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 7).im)
      rw [Q_39_7, E_im]
      exact (scale_B z hz0 hz1 15 7).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 8 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 8).im)
      rw [Q_39_8, E_im]
      exact (scale_B z hz0 hz1 15 8).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 9 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 9).im)
      rw [Q_39_9, E_im]
      exact (scale_B z hz0 hz1 15 9).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 10 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 10).im)
      rw [Q_39_10, E_im]
      exact (scale_B z hz0 hz1 15 10).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 11 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 11).im)
      rw [Q_39_11, E_im]
      exact (scale_B z hz0 hz1 15 11).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 12 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 12).im)
      rw [Q_39_12, E_im]
      exact (scale_B z hz0 hz1 15 12).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 13 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 13).im)
      rw [Q_39_13, E_im]
      exact (scale_B z hz0 hz1 15 13).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 14 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 14).im)
      rw [Q_39_14, E_im]
      exact (scale_B z hz0 hz1 15 14).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 15 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 15).im)
      rw [Q_39_15, E_im]
      exact (scale_B z hz0 hz1 15 15).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 16 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 16).im)
      rw [Q_39_16, E_im]
      exact (scale_B z hz0 hz1 15 16).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 17 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 17).im)
      rw [Q_39_17, E_im]
      exact (scale_B z hz0 hz1 15 17).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 18 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 18).im)
      rw [Q_39_18, E_im]
      exact (scale_B z hz0 hz1 15 18).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 19 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 19).im)
      rw [Q_39_19, E_im]
      exact (scale_B z hz0 hz1 15 19).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 20 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 20).im)
      rw [Q_39_20, E_im]
      exact (scale_B z hz0 hz1 15 20).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 21 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 21).im)
      rw [Q_39_21, E_im]
      exact (scale_B z hz0 hz1 15 21).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 22 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 22).im)
      rw [Q_39_22, E_im]
      exact (scale_B z hz0 hz1 15 22).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 23 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 23).im)
      rw [Q_39_23, E_im]
      exact (scale_B z hz0 hz1 15 23).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 24 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 0).re)
      rw [Q_39_24, E_re]
      exact (scale_A z hz0 hz1 15 0).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 25 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 1).re)
      rw [Q_39_25, E_re]
      exact (scale_A z hz0 hz1 15 1).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 26 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 2).re)
      rw [Q_39_26, E_re]
      exact (scale_A z hz0 hz1 15 2).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 27 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 3).re)
      rw [Q_39_27, E_re]
      exact (scale_A z hz0 hz1 15 3).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 28 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 4).re)
      rw [Q_39_28, E_re]
      exact (scale_A z hz0 hz1 15 4).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 29 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 5).re)
      rw [Q_39_29, E_re]
      exact (scale_A z hz0 hz1 15 5).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 30 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 6).re)
      rw [Q_39_30, E_re]
      exact (scale_A z hz0 hz1 15 6).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 31 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 7).re)
      rw [Q_39_31, E_re]
      exact (scale_A z hz0 hz1 15 7).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 32 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 8).re)
      rw [Q_39_32, E_re]
      exact (scale_A z hz0 hz1 15 8).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 33 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 9).re)
      rw [Q_39_33, E_re]
      exact (scale_A z hz0 hz1 15 9).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 34 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 10).re)
      rw [Q_39_34, E_re]
      exact (scale_A z hz0 hz1 15 10).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 35 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 11).re)
      rw [Q_39_35, E_re]
      exact (scale_A z hz0 hz1 15 11).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 36 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 12).re)
      rw [Q_39_36, E_re]
      exact (scale_A z hz0 hz1 15 12).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 37 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 13).re)
      rw [Q_39_37, E_re]
      exact (scale_A z hz0 hz1 15 13).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 38 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 14).re)
      rw [Q_39_38, E_re]
      exact (scale_A z hz0 hz1 15 14).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 39 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 15).re)
      rw [Q_39_39, E_re]
      exact (scale_A z hz0 hz1 15 15).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 40 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 16).re)
      rw [Q_39_40, E_re]
      exact (scale_A z hz0 hz1 15 16).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 41 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 17).re)
      rw [Q_39_41, E_re]
      exact (scale_A z hz0 hz1 15 17).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 42 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 18).re)
      rw [Q_39_42, E_re]
      exact (scale_A z hz0 hz1 15 18).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 43 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 19).re)
      rw [Q_39_43, E_re]
      exact (scale_A z hz0 hz1 15 19).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 44 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 20).re)
      rw [Q_39_44, E_re]
      exact (scale_A z hz0 hz1 15 20).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 45 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 21).re)
      rw [Q_39_45, E_re]
      exact (scale_A z hz0 hz1 15 21).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 46 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 22).re)
      rw [Q_39_46, E_re]
      exact (scale_A z hz0 hz1 15 22).symm
    · change CPhysLow074Mode2Rows14_15Clearing240.Q z 39 47 = scale z * ((CPhysLow074Mode2Rows14_15Clearing240.E (2 * z / d z) 15 23).re)
      rw [Q_39_47, E_re]
      exact (scale_A z hz0 hz1 15 23).symm
end CPhysLow074Mode2Rows14_15Clearing240
