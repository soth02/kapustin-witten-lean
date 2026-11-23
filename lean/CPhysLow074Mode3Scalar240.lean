import CPhysLow074Mode3Core240
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows06_07Clearing240
theorem certificate_sum8 (f : Fin 8 → ℝ) :
    (∑ k, f k) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + 0))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  rfl
noncomputable def idx : Fin 8 → List ℕ :=
  ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43],
    [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40],
    [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]
noncomputable def tab : Fin 8 → B557.Raw3 :=
  ![B074.Q_n3g0, B074.Q_n3g1, B074.Q_n3g2, B074.Q_n3g3,
    B074.Q_n3g4, B074.Q_n3g5, B074.Q_n3g6, B074.Q_n3g7]
noncomputable def Q (z : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun i j => ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
    B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z else 0
noncomputable def scale (z : ℝ) : ℝ :=
  16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2
noncomputable def d6 (h : ℝ) : ℝ :=
  16 + 1 / (4 * h ^ 2) + (h ^ 2 * (q h) ^ 2)⁻¹ * (2 * (s h) ^ 4)
noncomputable def d7 (h : ℝ) : ℝ :=
  17 + 1 / (4 * h ^ 2) - 4 / q h + 4 * p h / (q h) ^ 2 +
    (h ^ 2 * (q h) ^ 2)⁻¹ * (2 * (s h) ^ 4 + 8 * (s h) ^ 2 * h ^ 2 + 16 * h ^ 4)
noncomputable def o7 (h : ℝ) : ℝ := 2 - 4 / q h
noncomputable def u7 (h : ℝ) : ℝ := 8 - 12 / q h
theorem idx_0 : idx (0 : Fin 8) = [0, 9, 14, 16, 27, 37, 41, 42] := rfl
theorem tab_0 : tab (0 : Fin 8) = B074.Q_n3g0 := rfl
theorem idx_1 : idx (1 : Fin 8) = [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := rfl
theorem tab_1 : tab (1 : Fin 8) = B074.Q_n3g1 := rfl
theorem idx_2 : idx (2 : Fin 8) = [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := rfl
theorem tab_2 : tab (2 : Fin 8) = B074.Q_n3g2 := rfl
theorem idx_3 : idx (3 : Fin 8) = [3, 13, 17, 18, 24, 33, 38, 40] := rfl
theorem tab_3 : tab (3 : Fin 8) = B074.Q_n3g3 := rfl
theorem idx_4 : idx (4 : Fin 8) = [6, 45] := rfl
theorem tab_4 : tab (4 : Fin 8) = B074.Q_n3g4 := rfl
theorem idx_5 : idx (5 : Fin 8) = [7, 23, 32, 46] := rfl
theorem tab_5 : tab (5 : Fin 8) = B074.Q_n3g5 := rfl
theorem idx_6 : idx (6 : Fin 8) = [8, 22, 31, 47] := rfl
theorem tab_6 : tab (6 : Fin 8) = B074.Q_n3g6 := rfl
theorem idx_7 : idx (7 : Fin 8) = [21, 30] := rfl
theorem tab_7 : tab (7 : Fin 8) = B074.Q_n3g7 := rfl
theorem val48_0 : (0 : Fin (24+24)).val = 0 := rfl
theorem val48_1 : (1 : Fin (24+24)).val = 1 := rfl
theorem val48_2 : (2 : Fin (24+24)).val = 2 := rfl
theorem val48_3 : (3 : Fin (24+24)).val = 3 := rfl
theorem val48_4 : (4 : Fin (24+24)).val = 4 := rfl
theorem val48_5 : (5 : Fin (24+24)).val = 5 := rfl
theorem val48_6 : (6 : Fin (24+24)).val = 6 := rfl
theorem val48_7 : (7 : Fin (24+24)).val = 7 := rfl
theorem val48_8 : (8 : Fin (24+24)).val = 8 := rfl
theorem val48_9 : (9 : Fin (24+24)).val = 9 := rfl
theorem val48_10 : (10 : Fin (24+24)).val = 10 := rfl
theorem val48_11 : (11 : Fin (24+24)).val = 11 := rfl
theorem val48_12 : (12 : Fin (24+24)).val = 12 := rfl
theorem val48_13 : (13 : Fin (24+24)).val = 13 := rfl
theorem val48_14 : (14 : Fin (24+24)).val = 14 := rfl
theorem val48_15 : (15 : Fin (24+24)).val = 15 := rfl
theorem val48_16 : (16 : Fin (24+24)).val = 16 := rfl
theorem val48_17 : (17 : Fin (24+24)).val = 17 := rfl
theorem val48_18 : (18 : Fin (24+24)).val = 18 := rfl
theorem val48_19 : (19 : Fin (24+24)).val = 19 := rfl
theorem val48_20 : (20 : Fin (24+24)).val = 20 := rfl
theorem val48_21 : (21 : Fin (24+24)).val = 21 := rfl
theorem val48_22 : (22 : Fin (24+24)).val = 22 := rfl
theorem val48_23 : (23 : Fin (24+24)).val = 23 := rfl
theorem val48_24 : (24 : Fin (24+24)).val = 24 := rfl
theorem val48_25 : (25 : Fin (24+24)).val = 25 := rfl
theorem val48_26 : (26 : Fin (24+24)).val = 26 := rfl
theorem val48_27 : (27 : Fin (24+24)).val = 27 := rfl
theorem val48_28 : (28 : Fin (24+24)).val = 28 := rfl
theorem val48_29 : (29 : Fin (24+24)).val = 29 := rfl
theorem val48_30 : (30 : Fin (24+24)).val = 30 := rfl
theorem val48_31 : (31 : Fin (24+24)).val = 31 := rfl
theorem val48_32 : (32 : Fin (24+24)).val = 32 := rfl
theorem val48_33 : (33 : Fin (24+24)).val = 33 := rfl
theorem val48_34 : (34 : Fin (24+24)).val = 34 := rfl
theorem val48_35 : (35 : Fin (24+24)).val = 35 := rfl
theorem val48_36 : (36 : Fin (24+24)).val = 36 := rfl
theorem val48_37 : (37 : Fin (24+24)).val = 37 := rfl
theorem val48_38 : (38 : Fin (24+24)).val = 38 := rfl
theorem val48_39 : (39 : Fin (24+24)).val = 39 := rfl
theorem val48_40 : (40 : Fin (24+24)).val = 40 := rfl
theorem val48_41 : (41 : Fin (24+24)).val = 41 := rfl
theorem val48_42 : (42 : Fin (24+24)).val = 42 := rfl
theorem val48_43 : (43 : Fin (24+24)).val = 43 := rfl
theorem val48_44 : (44 : Fin (24+24)).val = 44 := rfl
theorem val48_45 : (45 : Fin (24+24)).val = 45 := rfl
theorem val48_46 : (46 : Fin (24+24)).val = 46 := rfl
theorem val48_47 : (47 : Fin (24+24)).val = 47 := rfl
theorem coeff_4_0_0 : B557.pget B074.Q_n3g4 0 0 = [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] := by decide
theorem coeff_4_0_1 : B557.pget B074.Q_n3g4 0 1 = [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] := by decide
theorem coeff_4_1_0 : B557.pget B074.Q_n3g4 1 0 = [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] := by decide
theorem coeff_4_1_1 : B557.pget B074.Q_n3g4 1 1 = [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] := by decide
theorem coeff_5_0_0 : B557.pget B074.Q_n3g5 0 0 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by decide
theorem coeff_5_0_1 : B557.pget B074.Q_n3g5 0 1 = [0, 0, -288, 0, -576, 0, 800, 0, 128, 0, 800, 0, -576, 0, -288, 0, 0] := by decide
theorem coeff_5_0_2 : B557.pget B074.Q_n3g5 0 2 = [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] := by decide
theorem coeff_5_0_3 : B557.pget B074.Q_n3g5 0 3 = [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] := by decide
theorem coeff_5_1_0 : B557.pget B074.Q_n3g5 1 0 = [0, 0, -288, 0, -576, 0, 800, 0, 128, 0, 800, 0, -576, 0, -288, 0, 0] := by decide
theorem coeff_5_1_1 : B557.pget B074.Q_n3g5 1 1 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by decide
theorem coeff_5_1_2 : B557.pget B074.Q_n3g5 1 2 = [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] := by decide
theorem coeff_5_1_3 : B557.pget B074.Q_n3g5 1 3 = [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] := by decide
theorem coeff_5_2_0 : B557.pget B074.Q_n3g5 2 0 = [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] := by decide
theorem coeff_5_2_1 : B557.pget B074.Q_n3g5 2 1 = [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] := by decide
theorem coeff_5_2_2 : B557.pget B074.Q_n3g5 2 2 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by decide
theorem coeff_5_2_3 : B557.pget B074.Q_n3g5 2 3 = [0, 0, 288, 0, 576, 0, -800, 0, -128, 0, -800, 0, 576, 0, 288, 0, 0] := by decide
theorem coeff_5_3_0 : B557.pget B074.Q_n3g5 3 0 = [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] := by decide
theorem coeff_5_3_1 : B557.pget B074.Q_n3g5 3 1 = [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] := by decide
theorem coeff_5_3_2 : B557.pget B074.Q_n3g5 3 2 = [0, 0, 288, 0, 576, 0, -800, 0, -128, 0, -800, 0, 576, 0, 288, 0, 0] := by decide
theorem coeff_5_3_3 : B557.pget B074.Q_n3g5 3 3 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by decide
theorem coeff_6_0_0 : B557.pget B074.Q_n3g6 0 0 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by decide
theorem coeff_6_0_1 : B557.pget B074.Q_n3g6 0 1 = [0, 0, 288, 0, 576, 0, -800, 0, -128, 0, -800, 0, 576, 0, 288, 0, 0] := by decide
theorem coeff_6_0_2 : B557.pget B074.Q_n3g6 0 2 = [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] := by decide
theorem coeff_6_0_3 : B557.pget B074.Q_n3g6 0 3 = [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] := by decide
theorem coeff_6_1_0 : B557.pget B074.Q_n3g6 1 0 = [0, 0, 288, 0, 576, 0, -800, 0, -128, 0, -800, 0, 576, 0, 288, 0, 0] := by decide
theorem coeff_6_1_1 : B557.pget B074.Q_n3g6 1 1 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by decide
theorem coeff_6_1_2 : B557.pget B074.Q_n3g6 1 2 = [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] := by decide
theorem coeff_6_1_3 : B557.pget B074.Q_n3g6 1 3 = [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] := by decide
theorem coeff_6_2_0 : B557.pget B074.Q_n3g6 2 0 = [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] := by decide
theorem coeff_6_2_1 : B557.pget B074.Q_n3g6 2 1 = [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] := by decide
theorem coeff_6_2_2 : B557.pget B074.Q_n3g6 2 2 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by decide
theorem coeff_6_2_3 : B557.pget B074.Q_n3g6 2 3 = [0, 0, -288, 0, -576, 0, 800, 0, 128, 0, 800, 0, -576, 0, -288, 0, 0] := by decide
theorem coeff_6_3_0 : B557.pget B074.Q_n3g6 3 0 = [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] := by decide
theorem coeff_6_3_1 : B557.pget B074.Q_n3g6 3 1 = [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] := by decide
theorem coeff_6_3_2 : B557.pget B074.Q_n3g6 3 2 = [0, 0, -288, 0, -576, 0, 800, 0, 128, 0, 800, 0, -576, 0, -288, 0, 0] := by decide
theorem coeff_6_3_3 : B557.pget B074.Q_n3g6 3 3 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by decide
theorem coeff_7_0_0 : B557.pget B074.Q_n3g7 0 0 = [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] := by decide
theorem coeff_7_0_1 : B557.pget B074.Q_n3g7 0 1 = [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] := by decide
theorem coeff_7_1_0 : B557.pget B074.Q_n3g7 1 0 = [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] := by decide
theorem coeff_7_1_1 : B557.pget B074.Q_n3g7 1 1 = [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] := by decide

theorem Q_6_0 (z : ℝ) : Q z 6 0 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_1 (z : ℝ) : Q z 6 1 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_2 (z : ℝ) : Q z 6 2 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_3 (z : ℝ) : Q z 6 3 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_4 (z : ℝ) : Q z 6 4 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_5 (z : ℝ) : Q z 6 5 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_6 (z : ℝ) : Q z 6 6 = B557.pev [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] z := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num
  change B557.pev (B557.pget _ _ _) z = _
  rw [coeff_4_0_0]
  norm_num

theorem Q_6_7 (z : ℝ) : Q z 6 7 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_8 (z : ℝ) : Q z 6 8 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_9 (z : ℝ) : Q z 6 9 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_10 (z : ℝ) : Q z 6 10 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_11 (z : ℝ) : Q z 6 11 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_12 (z : ℝ) : Q z 6 12 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_13 (z : ℝ) : Q z 6 13 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_14 (z : ℝ) : Q z 6 14 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_15 (z : ℝ) : Q z 6 15 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_16 (z : ℝ) : Q z 6 16 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_17 (z : ℝ) : Q z 6 17 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_18 (z : ℝ) : Q z 6 18 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_19 (z : ℝ) : Q z 6 19 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_20 (z : ℝ) : Q z 6 20 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_21 (z : ℝ) : Q z 6 21 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_22 (z : ℝ) : Q z 6 22 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_23 (z : ℝ) : Q z 6 23 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_24 (z : ℝ) : Q z 6 24 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_25 (z : ℝ) : Q z 6 25 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_26 (z : ℝ) : Q z 6 26 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_27 (z : ℝ) : Q z 6 27 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_28 (z : ℝ) : Q z 6 28 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_29 (z : ℝ) : Q z 6 29 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_30 (z : ℝ) : Q z 6 30 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_31 (z : ℝ) : Q z 6 31 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_32 (z : ℝ) : Q z 6 32 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_33 (z : ℝ) : Q z 6 33 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_34 (z : ℝ) : Q z 6 34 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_35 (z : ℝ) : Q z 6 35 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_36 (z : ℝ) : Q z 6 36 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_37 (z : ℝ) : Q z 6 37 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_38 (z : ℝ) : Q z 6 38 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_39 (z : ℝ) : Q z 6 39 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_40 (z : ℝ) : Q z 6 40 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_41 (z : ℝ) : Q z 6 41 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_42 (z : ℝ) : Q z 6 42 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_43 (z : ℝ) : Q z 6 43 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_44 (z : ℝ) : Q z 6 44 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_45 (z : ℝ) : Q z 6 45 = B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num
  change B557.pev (B557.pget _ _ _) z = _
  rw [coeff_4_0_1]
  norm_num

theorem Q_6_46 (z : ℝ) : Q z 6 46 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_6_47 (z : ℝ) : Q z 6 47 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_0 (z : ℝ) : Q z 30 0 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_1 (z : ℝ) : Q z 30 1 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_2 (z : ℝ) : Q z 30 2 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_3 (z : ℝ) : Q z 30 3 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_4 (z : ℝ) : Q z 30 4 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_5 (z : ℝ) : Q z 30 5 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_6 (z : ℝ) : Q z 30 6 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_7 (z : ℝ) : Q z 30 7 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_8 (z : ℝ) : Q z 30 8 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_9 (z : ℝ) : Q z 30 9 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_10 (z : ℝ) : Q z 30 10 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_11 (z : ℝ) : Q z 30 11 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_12 (z : ℝ) : Q z 30 12 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_13 (z : ℝ) : Q z 30 13 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_14 (z : ℝ) : Q z 30 14 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_15 (z : ℝ) : Q z 30 15 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_16 (z : ℝ) : Q z 30 16 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_17 (z : ℝ) : Q z 30 17 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_18 (z : ℝ) : Q z 30 18 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_19 (z : ℝ) : Q z 30 19 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_20 (z : ℝ) : Q z 30 20 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_21 (z : ℝ) : Q z 30 21 = B557.pev [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] z := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num
  change B557.pev (B557.pget _ _ _) z = _
  rw [coeff_7_1_0]
  norm_num

theorem Q_30_22 (z : ℝ) : Q z 30 22 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_23 (z : ℝ) : Q z 30 23 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_24 (z : ℝ) : Q z 30 24 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_25 (z : ℝ) : Q z 30 25 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_26 (z : ℝ) : Q z 30 26 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_27 (z : ℝ) : Q z 30 27 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_28 (z : ℝ) : Q z 30 28 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_29 (z : ℝ) : Q z 30 29 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_30 (z : ℝ) : Q z 30 30 = B557.pev [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] z := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num
  change B557.pev (B557.pget _ _ _) z = _
  rw [coeff_7_1_1]
  norm_num

theorem Q_30_31 (z : ℝ) : Q z 30 31 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_32 (z : ℝ) : Q z 30 32 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_33 (z : ℝ) : Q z 30 33 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_34 (z : ℝ) : Q z 30 34 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_35 (z : ℝ) : Q z 30 35 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_36 (z : ℝ) : Q z 30 36 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_37 (z : ℝ) : Q z 30 37 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_38 (z : ℝ) : Q z 30 38 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_39 (z : ℝ) : Q z 30 39 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_40 (z : ℝ) : Q z 30 40 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_41 (z : ℝ) : Q z 30 41 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_42 (z : ℝ) : Q z 30 42 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_43 (z : ℝ) : Q z 30 43 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_44 (z : ℝ) : Q z 30 44 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_45 (z : ℝ) : Q z 30 45 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_46 (z : ℝ) : Q z 30 46 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_30_47 (z : ℝ) : Q z 30 47 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_0 (z : ℝ) : Q z 7 0 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_1 (z : ℝ) : Q z 7 1 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_2 (z : ℝ) : Q z 7 2 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_3 (z : ℝ) : Q z 7 3 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_4 (z : ℝ) : Q z 7 4 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_5 (z : ℝ) : Q z 7 5 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_6 (z : ℝ) : Q z 7 6 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_7 (z : ℝ) : Q z 7 7 = B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num
  change B557.pev (B557.pget _ _ _) z = _
  rw [coeff_5_0_0]
  norm_num

theorem Q_7_8 (z : ℝ) : Q z 7 8 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_9 (z : ℝ) : Q z 7 9 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_10 (z : ℝ) : Q z 7 10 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_11 (z : ℝ) : Q z 7 11 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_12 (z : ℝ) : Q z 7 12 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_13 (z : ℝ) : Q z 7 13 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_14 (z : ℝ) : Q z 7 14 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_15 (z : ℝ) : Q z 7 15 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_16 (z : ℝ) : Q z 7 16 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_17 (z : ℝ) : Q z 7 17 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_18 (z : ℝ) : Q z 7 18 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_19 (z : ℝ) : Q z 7 19 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_20 (z : ℝ) : Q z 7 20 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_21 (z : ℝ) : Q z 7 21 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_22 (z : ℝ) : Q z 7 22 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_23 (z : ℝ) : Q z 7 23 = B557.pev [0, 0, -288, 0, -576, 0, 800, 0, 128, 0, 800, 0, -576, 0, -288, 0, 0] z := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num
  change B557.pev (B557.pget _ _ _) z = _
  rw [coeff_5_0_1]
  norm_num

theorem Q_7_24 (z : ℝ) : Q z 7 24 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_25 (z : ℝ) : Q z 7 25 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_26 (z : ℝ) : Q z 7 26 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_27 (z : ℝ) : Q z 7 27 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_28 (z : ℝ) : Q z 7 28 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_29 (z : ℝ) : Q z 7 29 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_30 (z : ℝ) : Q z 7 30 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_31 (z : ℝ) : Q z 7 31 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_32 (z : ℝ) : Q z 7 32 = B557.pev [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] z := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num
  change B557.pev (B557.pget _ _ _) z = _
  rw [coeff_5_0_2]
  norm_num

theorem Q_7_33 (z : ℝ) : Q z 7 33 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_34 (z : ℝ) : Q z 7 34 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_35 (z : ℝ) : Q z 7 35 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_36 (z : ℝ) : Q z 7 36 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_37 (z : ℝ) : Q z 7 37 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_38 (z : ℝ) : Q z 7 38 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_39 (z : ℝ) : Q z 7 39 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_40 (z : ℝ) : Q z 7 40 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_41 (z : ℝ) : Q z 7 41 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_42 (z : ℝ) : Q z 7 42 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_43 (z : ℝ) : Q z 7 43 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_44 (z : ℝ) : Q z 7 44 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_45 (z : ℝ) : Q z 7 45 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_7_46 (z : ℝ) : Q z 7 46 = B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num
  change B557.pev (B557.pget _ _ _) z = _
  rw [coeff_5_0_3]
  norm_num

theorem Q_7_47 (z : ℝ) : Q z 7 47 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_0 (z : ℝ) : Q z 31 0 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_1 (z : ℝ) : Q z 31 1 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_2 (z : ℝ) : Q z 31 2 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_3 (z : ℝ) : Q z 31 3 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_4 (z : ℝ) : Q z 31 4 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_5 (z : ℝ) : Q z 31 5 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_6 (z : ℝ) : Q z 31 6 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_7 (z : ℝ) : Q z 31 7 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_8 (z : ℝ) : Q z 31 8 = B557.pev [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] z := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num
  change B557.pev (B557.pget _ _ _) z = _
  rw [coeff_6_2_0]
  norm_num

theorem Q_31_9 (z : ℝ) : Q z 31 9 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_10 (z : ℝ) : Q z 31 10 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_11 (z : ℝ) : Q z 31 11 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_12 (z : ℝ) : Q z 31 12 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_13 (z : ℝ) : Q z 31 13 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_14 (z : ℝ) : Q z 31 14 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_15 (z : ℝ) : Q z 31 15 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_16 (z : ℝ) : Q z 31 16 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_17 (z : ℝ) : Q z 31 17 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_18 (z : ℝ) : Q z 31 18 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_19 (z : ℝ) : Q z 31 19 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_20 (z : ℝ) : Q z 31 20 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_21 (z : ℝ) : Q z 31 21 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_22 (z : ℝ) : Q z 31 22 = B557.pev [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] z := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num
  change B557.pev (B557.pget _ _ _) z = _
  rw [coeff_6_2_1]
  norm_num

theorem Q_31_23 (z : ℝ) : Q z 31 23 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_24 (z : ℝ) : Q z 31 24 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_25 (z : ℝ) : Q z 31 25 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_26 (z : ℝ) : Q z 31 26 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_27 (z : ℝ) : Q z 31 27 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_28 (z : ℝ) : Q z 31 28 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_29 (z : ℝ) : Q z 31 29 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_30 (z : ℝ) : Q z 31 30 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_31 (z : ℝ) : Q z 31 31 = B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num
  change B557.pev (B557.pget _ _ _) z = _
  rw [coeff_6_2_2]
  norm_num

theorem Q_31_32 (z : ℝ) : Q z 31 32 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_33 (z : ℝ) : Q z 31 33 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_34 (z : ℝ) : Q z 31 34 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_35 (z : ℝ) : Q z 31 35 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_36 (z : ℝ) : Q z 31 36 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_37 (z : ℝ) : Q z 31 37 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_38 (z : ℝ) : Q z 31 38 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_39 (z : ℝ) : Q z 31 39 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_40 (z : ℝ) : Q z 31 40 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_41 (z : ℝ) : Q z 31 41 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_42 (z : ℝ) : Q z 31 42 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_43 (z : ℝ) : Q z 31 43 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_44 (z : ℝ) : Q z 31 44 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_45 (z : ℝ) : Q z 31 45 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_46 (z : ℝ) : Q z 31 46 = 0 := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num

theorem Q_31_47 (z : ℝ) : Q z 31 47 = B557.pev [0, 0, -288, 0, -576, 0, 800, 0, 128, 0, 800, 0, -576, 0, -288, 0, 0] z := by
  simp only [Q, certificate_sum8]
  simp only [idx_0, tab_0, idx_1, tab_1, idx_2, tab_2, idx_3, tab_3, idx_4, tab_4, idx_5, tab_5, idx_6, tab_6, idx_7, tab_7, val48_0, val48_1, val48_2, val48_3, val48_4, val48_5, val48_6, val48_7, val48_8, val48_9, val48_10, val48_11, val48_12, val48_13, val48_14, val48_15, val48_16, val48_17, val48_18, val48_19, val48_20, val48_21, val48_22, val48_23, val48_24, val48_25, val48_26, val48_27, val48_28, val48_29, val48_30, val48_31, val48_32, val48_33, val48_34, val48_35, val48_36, val48_37, val48_38, val48_39, val48_40, val48_41, val48_42, val48_43, val48_44, val48_45, val48_46, val48_47]
  norm_num
  change B557.pev (B557.pget _ _ _) z = _
  rw [coeff_6_2_3]
  norm_num

theorem scalar_6_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] z = scale z * (d6 h) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, scale, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_6_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z = scale z * (8) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, scale, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_30_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] z = scale z * (-8) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, scale, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_30_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] z = scale z * (d6 h) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, scale, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_7_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z = scale z * (d7 h) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, scale, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_7_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [0, 0, -288, 0, -576, 0, 800, 0, 128, 0, 800, 0, -576, 0, -288, 0, 0] z = scale z * (o7 h) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, scale, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_7_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] z = scale z * (-u7 h) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, scale, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_7_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z = scale z * (8) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, scale, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_31_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] z = scale z * (u7 h) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, scale, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_31_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] z = scale z * (-8) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, scale, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_31_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z = scale z * (d7 h) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, scale, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_31_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [0, 0, -288, 0, -576, 0, 800, 0, 128, 0, 800, 0, -576, 0, -288, 0, 0] z = scale z * (o7 h) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, scale, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring
end CPhysLow074Mode3Rows06_07Clearing240
