import Dense04Data

set_option autoImplicit false

open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal

namespace CPhysUnit557DenseRows04Polynomial275

theorem sum48 (g : Fin (24 + 24) → ℝ) :
    (∑ m : Fin (24 + 24), g m) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 + g 13 + g 14 + g 15 + g 16 + g 17 + g 18 + g 19 + g 20 + g 21 + g 22 + g 23 + g 24 + g 25 + g 26 + g 27 + g 28 + g 29 + g 30 + g 31 + g 32 + g 33 + g 34 + g 35 + g 36 + g 37 + g 38 + g 39 + g 40 + g 41 + g 42 + g 43 + g 44 + g 45 + g 46 + g 47 := by
  simp [Fin.sum_univ_succ]
  ring

theorem sum_smul_embed (w : Fin 8 → ℝ) (f : Fin 8 → Fin 8 → ℕ → ℕ → ℝ) :
    (∑ l : Fin 8, w l • embed (f l)) = embed (fun b r c => ∑ l : Fin 8, w l * f l b r c) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, embed, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  split_ifs <;> simp [Finset.mul_sum]

theorem A48_eq_embed (z : ℝ) : A48 z = embed (A_loc z) :=
  sum_smul_embed (fun l => e z ^ l.val * d z ^ (7 - l.val)) rawAt

theorem B48_eq_embed (z : ℝ) : B48 z = embed (B_loc z) :=
  sum_smul_embed (fun l => 2 * (l.val : ℝ) * e z ^ (l.val - 1) * d z ^ (8 - l.val)) rawAt

theorem groups_0 : groups 0 = [0, 9, 14, 16, 27, 37, 41, 42] := rfl
theorem groups_1 : groups 1 = [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := rfl
theorem groups_2 : groups 2 = [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := rfl
theorem groups_3 : groups 3 = [3, 13, 17, 18, 24, 33, 38, 40] := rfl
theorem groups_4 : groups 4 = [6, 45] := rfl
theorem groups_5 : groups 5 = [7, 23, 32, 46] := rfl
theorem groups_6 : groups 6 = [8, 22, 31, 47] := rfl
theorem groups_7 : groups 7 = [21, 30] := rfl

theorem embed_unfold (f : Fin 8 → ℕ → ℕ → ℝ) (i j : Fin (24 + 24)) :
    embed f i j =
      (if i.val ∈ [0, 9, 14, 16, 27, 37, 41, 42] ∧ j.val ∈ [0, 9, 14, 16, 27, 37, 41, 42] then f 0 ([0, 9, 14, 16, 27, 37, 41, 42].idxOf i.val) ([0, 9, 14, 16, 27, 37, 41, 42].idxOf j.val) else 0) +
      (if i.val ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] ∧ j.val ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] then f 1 ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf i.val) ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf j.val) else 0) +
      (if i.val ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] ∧ j.val ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] then f 2 ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf i.val) ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf j.val) else 0) +
      (if i.val ∈ [3, 13, 17, 18, 24, 33, 38, 40] ∧ j.val ∈ [3, 13, 17, 18, 24, 33, 38, 40] then f 3 ([3, 13, 17, 18, 24, 33, 38, 40].idxOf i.val) ([3, 13, 17, 18, 24, 33, 38, 40].idxOf j.val) else 0) +
      (if i.val ∈ [6, 45] ∧ j.val ∈ [6, 45] then f 4 ([6, 45].idxOf i.val) ([6, 45].idxOf j.val) else 0) +
      (if i.val ∈ [7, 23, 32, 46] ∧ j.val ∈ [7, 23, 32, 46] then f 5 ([7, 23, 32, 46].idxOf i.val) ([7, 23, 32, 46].idxOf j.val) else 0) +
      (if i.val ∈ [8, 22, 31, 47] ∧ j.val ∈ [8, 22, 31, 47] then f 6 ([8, 22, 31, 47].idxOf i.val) ([8, 22, 31, 47].idxOf j.val) else 0) +
      (if i.val ∈ [21, 30] ∧ j.val ∈ [21, 30] then f 7 ([21, 30].idxOf i.val) ([21, 30].idxOf j.val) else 0) := by
  unfold embed
  rw [Fin.sum_univ_eight, groups_0, groups_1, groups_2, groups_3, groups_4, groups_5, groups_6, groups_7]


theorem embed_row2_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 2 m = if m.val ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] then f 2 0 ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (2 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (2 : ℕ) ∉ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h2 : (2 : ℕ) ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h2i : [2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf (2 : ℕ) = 0 := rfl
  have h3 : (2 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (2 : ℕ) ∉ [6, 45] := by decide
  have h5 : (2 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (2 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (2 : ℕ) ∉ [21, 30] := by decide
  have hval : (2 : Fin (24 + 24)).val = 2 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h2i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row4_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 4 m = if m.val ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] then f 2 1 ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (4 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (4 : ℕ) ∉ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h2 : (4 : ℕ) ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h2i : [2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf (4 : ℕ) = 1 := rfl
  have h3 : (4 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (4 : ℕ) ∉ [6, 45] := by decide
  have h5 : (4 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (4 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (4 : ℕ) ∉ [21, 30] := by decide
  have hval : (4 : Fin (24 + 24)).val = 4 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h2i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row11_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 11 m = if m.val ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] then f 2 2 ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (11 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (11 : ℕ) ∉ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h2 : (11 : ℕ) ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h2i : [2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf (11 : ℕ) = 2 := rfl
  have h3 : (11 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (11 : ℕ) ∉ [6, 45] := by decide
  have h5 : (11 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (11 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (11 : ℕ) ∉ [21, 30] := by decide
  have hval : (11 : Fin (24 + 24)).val = 11 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h2i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row12_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 12 m = if m.val ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] then f 2 3 ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (12 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (12 : ℕ) ∉ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h2 : (12 : ℕ) ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h2i : [2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf (12 : ℕ) = 3 := rfl
  have h3 : (12 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (12 : ℕ) ∉ [6, 45] := by decide
  have h5 : (12 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (12 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (12 : ℕ) ∉ [21, 30] := by decide
  have hval : (12 : Fin (24 + 24)).val = 12 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h2i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row19_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 19 m = if m.val ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] then f 2 4 ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (19 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (19 : ℕ) ∉ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h2 : (19 : ℕ) ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h2i : [2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf (19 : ℕ) = 4 := rfl
  have h3 : (19 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (19 : ℕ) ∉ [6, 45] := by decide
  have h5 : (19 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (19 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (19 : ℕ) ∉ [21, 30] := by decide
  have hval : (19 : Fin (24 + 24)).val = 19 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h2i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row25_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 25 m = if m.val ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] then f 2 5 ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (25 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (25 : ℕ) ∉ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h2 : (25 : ℕ) ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h2i : [2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf (25 : ℕ) = 5 := rfl
  have h3 : (25 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (25 : ℕ) ∉ [6, 45] := by decide
  have h5 : (25 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (25 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (25 : ℕ) ∉ [21, 30] := by decide
  have hval : (25 : Fin (24 + 24)).val = 25 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h2i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row29_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 29 m = if m.val ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] then f 2 6 ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (29 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (29 : ℕ) ∉ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h2 : (29 : ℕ) ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h2i : [2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf (29 : ℕ) = 6 := rfl
  have h3 : (29 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (29 : ℕ) ∉ [6, 45] := by decide
  have h5 : (29 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (29 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (29 : ℕ) ∉ [21, 30] := by decide
  have hval : (29 : Fin (24 + 24)).val = 29 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h2i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row34_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 34 m = if m.val ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] then f 2 7 ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (34 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (34 : ℕ) ∉ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h2 : (34 : ℕ) ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h2i : [2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf (34 : ℕ) = 7 := rfl
  have h3 : (34 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (34 : ℕ) ∉ [6, 45] := by decide
  have h5 : (34 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (34 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (34 : ℕ) ∉ [21, 30] := by decide
  have hval : (34 : Fin (24 + 24)).val = 34 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h2i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row39_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 39 m = if m.val ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] then f 2 8 ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (39 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (39 : ℕ) ∉ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h2 : (39 : ℕ) ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h2i : [2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf (39 : ℕ) = 8 := rfl
  have h3 : (39 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (39 : ℕ) ∉ [6, 45] := by decide
  have h5 : (39 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (39 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (39 : ℕ) ∉ [21, 30] := by decide
  have hval : (39 : Fin (24 + 24)).val = 39 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h2i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row44_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 44 m = if m.val ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] then f 2 9 ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (44 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (44 : ℕ) ∉ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h2 : (44 : ℕ) ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h2i : [2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf (44 : ℕ) = 9 := rfl
  have h3 : (44 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (44 : ℕ) ∉ [6, 45] := by decide
  have h5 : (44 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (44 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (44 : ℕ) ∉ [21, 30] := by decide
  have hval : (44 : Fin (24 + 24)).val = 44 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h2i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row1_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 1 m = if m.val ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] then f 1 0 ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (1 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (1 : ℕ) ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h1i : [1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf (1 : ℕ) = 0 := rfl
  have h2 : (1 : ℕ) ∉ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h3 : (1 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (1 : ℕ) ∉ [6, 45] := by decide
  have h5 : (1 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (1 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (1 : ℕ) ∉ [21, 30] := by decide
  have hval : (1 : Fin (24 + 24)).val = 1 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h1i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row5_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 5 m = if m.val ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] then f 1 1 ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (5 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (5 : ℕ) ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h1i : [1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf (5 : ℕ) = 1 := rfl
  have h2 : (5 : ℕ) ∉ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h3 : (5 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (5 : ℕ) ∉ [6, 45] := by decide
  have h5 : (5 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (5 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (5 : ℕ) ∉ [21, 30] := by decide
  have hval : (5 : Fin (24 + 24)).val = 5 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h1i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row10_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 10 m = if m.val ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] then f 1 2 ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (10 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (10 : ℕ) ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h1i : [1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf (10 : ℕ) = 2 := rfl
  have h2 : (10 : ℕ) ∉ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h3 : (10 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (10 : ℕ) ∉ [6, 45] := by decide
  have h5 : (10 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (10 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (10 : ℕ) ∉ [21, 30] := by decide
  have hval : (10 : Fin (24 + 24)).val = 10 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h1i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row15_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 15 m = if m.val ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] then f 1 3 ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (15 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (15 : ℕ) ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h1i : [1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf (15 : ℕ) = 3 := rfl
  have h2 : (15 : ℕ) ∉ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h3 : (15 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (15 : ℕ) ∉ [6, 45] := by decide
  have h5 : (15 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (15 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (15 : ℕ) ∉ [21, 30] := by decide
  have hval : (15 : Fin (24 + 24)).val = 15 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h1i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row20_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 20 m = if m.val ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] then f 1 4 ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (20 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (20 : ℕ) ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h1i : [1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf (20 : ℕ) = 4 := rfl
  have h2 : (20 : ℕ) ∉ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h3 : (20 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (20 : ℕ) ∉ [6, 45] := by decide
  have h5 : (20 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (20 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (20 : ℕ) ∉ [21, 30] := by decide
  have hval : (20 : Fin (24 + 24)).val = 20 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h1i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row26_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 26 m = if m.val ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] then f 1 5 ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (26 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (26 : ℕ) ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h1i : [1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf (26 : ℕ) = 5 := rfl
  have h2 : (26 : ℕ) ∉ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h3 : (26 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (26 : ℕ) ∉ [6, 45] := by decide
  have h5 : (26 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (26 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (26 : ℕ) ∉ [21, 30] := by decide
  have hval : (26 : Fin (24 + 24)).val = 26 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h1i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row28_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 28 m = if m.val ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] then f 1 6 ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (28 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (28 : ℕ) ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h1i : [1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf (28 : ℕ) = 6 := rfl
  have h2 : (28 : ℕ) ∉ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h3 : (28 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (28 : ℕ) ∉ [6, 45] := by decide
  have h5 : (28 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (28 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (28 : ℕ) ∉ [21, 30] := by decide
  have hval : (28 : Fin (24 + 24)).val = 28 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h1i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row35_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 35 m = if m.val ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] then f 1 7 ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (35 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (35 : ℕ) ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h1i : [1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf (35 : ℕ) = 7 := rfl
  have h2 : (35 : ℕ) ∉ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h3 : (35 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (35 : ℕ) ∉ [6, 45] := by decide
  have h5 : (35 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (35 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (35 : ℕ) ∉ [21, 30] := by decide
  have hval : (35 : Fin (24 + 24)).val = 35 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h1i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row36_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 36 m = if m.val ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] then f 1 8 ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (36 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (36 : ℕ) ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h1i : [1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf (36 : ℕ) = 8 := rfl
  have h2 : (36 : ℕ) ∉ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h3 : (36 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (36 : ℕ) ∉ [6, 45] := by decide
  have h5 : (36 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (36 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (36 : ℕ) ∉ [21, 30] := by decide
  have hval : (36 : Fin (24 + 24)).val = 36 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h1i, false_and, true_and, if_false, zero_add, add_zero]

theorem embed_row43_ite (f : Fin 8 → ℕ → ℕ → ℝ) (m : Fin (24 + 24)) :
    embed f 43 m = if m.val ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] then f 1 9 ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf m.val) else 0 := by
  rw [embed_unfold]
  have h0 : (43 : ℕ) ∉ [0, 9, 14, 16, 27, 37, 41, 42] := by decide
  have h1 : (43 : ℕ) ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
  have h1i : [1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf (43 : ℕ) = 9 := rfl
  have h2 : (43 : ℕ) ∉ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
  have h3 : (43 : ℕ) ∉ [3, 13, 17, 18, 24, 33, 38, 40] := by decide
  have h4 : (43 : ℕ) ∉ [6, 45] := by decide
  have h5 : (43 : ℕ) ∉ [7, 23, 32, 46] := by decide
  have h6 : (43 : ℕ) ∉ [8, 22, 31, 47] := by decide
  have h7 : (43 : ℕ) ∉ [21, 30] := by decide
  have hval : (43 : Fin (24 + 24)).val = 43 := rfl
  simp only [hval, h0, h1, h2, h3, h4, h5, h6, h7, h1i, false_and, true_and, if_false, zero_add, add_zero]


theorem embed_row4_sum (f : Fin 8 → ℕ → ℕ → ℝ) (F : Fin (24 + 24) → ℝ) :
    ∑ m : Fin (24 + 24), embed f 4 m * F m =
      f 2 1 0 * F 2 + f 2 1 1 * F 4 + f 2 1 2 * F 11 + f 2 1 3 * F 12 +
      f 2 1 4 * F 19 + f 2 1 5 * F 25 + f 2 1 6 * F 29 + f 2 1 7 * F 34 +
      f 2 1 8 * F 39 + f 2 1 9 * F 44 := by
  simp only [embed_row4_ite f]
  rw [sum48]
  change 0 * F 0 + 0 * F 1 + f 2 1 0 * F 2 + 0 * F 3 + f 2 1 1 * F 4 + 0 * F 5 + 0 * F 6 + 0 * F 7 + 0 * F 8 + 0 * F 9 + 0 * F 10 + f 2 1 2 * F 11 + f 2 1 3 * F 12 + 0 * F 13 + 0 * F 14 + 0 * F 15 + 0 * F 16 + 0 * F 17 + 0 * F 18 + f 2 1 4 * F 19 + 0 * F 20 + 0 * F 21 + 0 * F 22 + 0 * F 23 + 0 * F 24 + f 2 1 5 * F 25 + 0 * F 26 + 0 * F 27 + 0 * F 28 + f 2 1 6 * F 29 + 0 * F 30 + 0 * F 31 + 0 * F 32 + 0 * F 33 + f 2 1 7 * F 34 + 0 * F 35 + 0 * F 36 + 0 * F 37 + 0 * F 38 + f 2 1 8 * F 39 + 0 * F 40 + 0 * F 41 + 0 * F 42 + 0 * F 43 + f 2 1 9 * F 44 + 0 * F 45 + 0 * F 46 + 0 * F 47 = _
  ring

theorem embed_row28_sum (f : Fin 8 → ℕ → ℕ → ℝ) (F : Fin (24 + 24) → ℝ) :
    ∑ m : Fin (24 + 24), embed f 28 m * F m =
      f 1 6 0 * F 1 + f 1 6 1 * F 5 + f 1 6 2 * F 10 + f 1 6 3 * F 15 +
      f 1 6 4 * F 20 + f 1 6 5 * F 26 + f 1 6 6 * F 28 + f 1 6 7 * F 35 +
      f 1 6 8 * F 36 + f 1 6 9 * F 43 := by
  simp only [embed_row28_ite f]
  rw [sum48]
  change 0 * F 0 + f 1 6 0 * F 1 + 0 * F 2 + 0 * F 3 + 0 * F 4 + f 1 6 1 * F 5 + 0 * F 6 + 0 * F 7 + 0 * F 8 + 0 * F 9 + f 1 6 2 * F 10 + 0 * F 11 + 0 * F 12 + 0 * F 13 + 0 * F 14 + f 1 6 3 * F 15 + 0 * F 16 + 0 * F 17 + 0 * F 18 + 0 * F 19 + f 1 6 4 * F 20 + 0 * F 21 + 0 * F 22 + 0 * F 23 + 0 * F 24 + 0 * F 25 + f 1 6 5 * F 26 + 0 * F 27 + f 1 6 6 * F 28 + 0 * F 29 + 0 * F 30 + 0 * F 31 + 0 * F 32 + 0 * F 33 + 0 * F 34 + f 1 6 7 * F 35 + f 1 6 8 * F 36 + 0 * F 37 + 0 * F 38 + 0 * F 39 + 0 * F 40 + 0 * F 41 + 0 * F 42 + f 1 6 9 * F 43 + 0 * F 44 + 0 * F 45 + 0 * F 46 + 0 * F 47 = _
  ring


theorem embed_mul_4_2 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 4 2 = f 2 1 0 * g 2 0 0 + f 2 1 1 * g 2 1 0 + f 2 1 2 * g 2 2 0 + f 2 1 3 * g 2 3 0 + f 2 1 4 * g 2 4 0 + f 2 1 5 * g 2 5 0 + f 2 1 6 * g 2 6 0 + f 2 1 7 * g 2 7 0 + f 2 1 8 * g 2 8 0 + f 2 1 9 * g 2 9 0 := by
  rw [Matrix.mul_apply, embed_row4_sum f (fun m => embed g m 2)]
  rw [embed_row2_ite, embed_row4_ite, embed_row11_ite, embed_row12_ite, embed_row19_ite, embed_row25_ite, embed_row29_ite, embed_row34_ite, embed_row39_ite, embed_row44_ite]
  rfl

theorem embed_mul_4_4 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 4 4 = f 2 1 0 * g 2 0 1 + f 2 1 1 * g 2 1 1 + f 2 1 2 * g 2 2 1 + f 2 1 3 * g 2 3 1 + f 2 1 4 * g 2 4 1 + f 2 1 5 * g 2 5 1 + f 2 1 6 * g 2 6 1 + f 2 1 7 * g 2 7 1 + f 2 1 8 * g 2 8 1 + f 2 1 9 * g 2 9 1 := by
  rw [Matrix.mul_apply, embed_row4_sum f (fun m => embed g m 4)]
  rw [embed_row2_ite, embed_row4_ite, embed_row11_ite, embed_row12_ite, embed_row19_ite, embed_row25_ite, embed_row29_ite, embed_row34_ite, embed_row39_ite, embed_row44_ite]
  rfl

theorem embed_mul_4_11 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 4 11 = f 2 1 0 * g 2 0 2 + f 2 1 1 * g 2 1 2 + f 2 1 2 * g 2 2 2 + f 2 1 3 * g 2 3 2 + f 2 1 4 * g 2 4 2 + f 2 1 5 * g 2 5 2 + f 2 1 6 * g 2 6 2 + f 2 1 7 * g 2 7 2 + f 2 1 8 * g 2 8 2 + f 2 1 9 * g 2 9 2 := by
  rw [Matrix.mul_apply, embed_row4_sum f (fun m => embed g m 11)]
  rw [embed_row2_ite, embed_row4_ite, embed_row11_ite, embed_row12_ite, embed_row19_ite, embed_row25_ite, embed_row29_ite, embed_row34_ite, embed_row39_ite, embed_row44_ite]
  rfl

theorem embed_mul_4_12 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 4 12 = f 2 1 0 * g 2 0 3 + f 2 1 1 * g 2 1 3 + f 2 1 2 * g 2 2 3 + f 2 1 3 * g 2 3 3 + f 2 1 4 * g 2 4 3 + f 2 1 5 * g 2 5 3 + f 2 1 6 * g 2 6 3 + f 2 1 7 * g 2 7 3 + f 2 1 8 * g 2 8 3 + f 2 1 9 * g 2 9 3 := by
  rw [Matrix.mul_apply, embed_row4_sum f (fun m => embed g m 12)]
  rw [embed_row2_ite, embed_row4_ite, embed_row11_ite, embed_row12_ite, embed_row19_ite, embed_row25_ite, embed_row29_ite, embed_row34_ite, embed_row39_ite, embed_row44_ite]
  rfl

theorem embed_mul_4_19 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 4 19 = f 2 1 0 * g 2 0 4 + f 2 1 1 * g 2 1 4 + f 2 1 2 * g 2 2 4 + f 2 1 3 * g 2 3 4 + f 2 1 4 * g 2 4 4 + f 2 1 5 * g 2 5 4 + f 2 1 6 * g 2 6 4 + f 2 1 7 * g 2 7 4 + f 2 1 8 * g 2 8 4 + f 2 1 9 * g 2 9 4 := by
  rw [Matrix.mul_apply, embed_row4_sum f (fun m => embed g m 19)]
  rw [embed_row2_ite, embed_row4_ite, embed_row11_ite, embed_row12_ite, embed_row19_ite, embed_row25_ite, embed_row29_ite, embed_row34_ite, embed_row39_ite, embed_row44_ite]
  rfl

theorem embed_mul_4_25 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 4 25 = f 2 1 0 * g 2 0 5 + f 2 1 1 * g 2 1 5 + f 2 1 2 * g 2 2 5 + f 2 1 3 * g 2 3 5 + f 2 1 4 * g 2 4 5 + f 2 1 5 * g 2 5 5 + f 2 1 6 * g 2 6 5 + f 2 1 7 * g 2 7 5 + f 2 1 8 * g 2 8 5 + f 2 1 9 * g 2 9 5 := by
  rw [Matrix.mul_apply, embed_row4_sum f (fun m => embed g m 25)]
  rw [embed_row2_ite, embed_row4_ite, embed_row11_ite, embed_row12_ite, embed_row19_ite, embed_row25_ite, embed_row29_ite, embed_row34_ite, embed_row39_ite, embed_row44_ite]
  rfl

theorem embed_mul_4_29 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 4 29 = f 2 1 0 * g 2 0 6 + f 2 1 1 * g 2 1 6 + f 2 1 2 * g 2 2 6 + f 2 1 3 * g 2 3 6 + f 2 1 4 * g 2 4 6 + f 2 1 5 * g 2 5 6 + f 2 1 6 * g 2 6 6 + f 2 1 7 * g 2 7 6 + f 2 1 8 * g 2 8 6 + f 2 1 9 * g 2 9 6 := by
  rw [Matrix.mul_apply, embed_row4_sum f (fun m => embed g m 29)]
  rw [embed_row2_ite, embed_row4_ite, embed_row11_ite, embed_row12_ite, embed_row19_ite, embed_row25_ite, embed_row29_ite, embed_row34_ite, embed_row39_ite, embed_row44_ite]
  rfl

theorem embed_mul_4_34 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 4 34 = f 2 1 0 * g 2 0 7 + f 2 1 1 * g 2 1 7 + f 2 1 2 * g 2 2 7 + f 2 1 3 * g 2 3 7 + f 2 1 4 * g 2 4 7 + f 2 1 5 * g 2 5 7 + f 2 1 6 * g 2 6 7 + f 2 1 7 * g 2 7 7 + f 2 1 8 * g 2 8 7 + f 2 1 9 * g 2 9 7 := by
  rw [Matrix.mul_apply, embed_row4_sum f (fun m => embed g m 34)]
  rw [embed_row2_ite, embed_row4_ite, embed_row11_ite, embed_row12_ite, embed_row19_ite, embed_row25_ite, embed_row29_ite, embed_row34_ite, embed_row39_ite, embed_row44_ite]
  rfl

theorem embed_mul_4_39 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 4 39 = f 2 1 0 * g 2 0 8 + f 2 1 1 * g 2 1 8 + f 2 1 2 * g 2 2 8 + f 2 1 3 * g 2 3 8 + f 2 1 4 * g 2 4 8 + f 2 1 5 * g 2 5 8 + f 2 1 6 * g 2 6 8 + f 2 1 7 * g 2 7 8 + f 2 1 8 * g 2 8 8 + f 2 1 9 * g 2 9 8 := by
  rw [Matrix.mul_apply, embed_row4_sum f (fun m => embed g m 39)]
  rw [embed_row2_ite, embed_row4_ite, embed_row11_ite, embed_row12_ite, embed_row19_ite, embed_row25_ite, embed_row29_ite, embed_row34_ite, embed_row39_ite, embed_row44_ite]
  rfl

theorem embed_mul_4_44 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 4 44 = f 2 1 0 * g 2 0 9 + f 2 1 1 * g 2 1 9 + f 2 1 2 * g 2 2 9 + f 2 1 3 * g 2 3 9 + f 2 1 4 * g 2 4 9 + f 2 1 5 * g 2 5 9 + f 2 1 6 * g 2 6 9 + f 2 1 7 * g 2 7 9 + f 2 1 8 * g 2 8 9 + f 2 1 9 * g 2 9 9 := by
  rw [Matrix.mul_apply, embed_row4_sum f (fun m => embed g m 44)]
  rw [embed_row2_ite, embed_row4_ite, embed_row11_ite, embed_row12_ite, embed_row19_ite, embed_row25_ite, embed_row29_ite, embed_row34_ite, embed_row39_ite, embed_row44_ite]
  rfl

theorem embed_mul_28_1 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 28 1 = f 1 6 0 * g 1 0 0 + f 1 6 1 * g 1 1 0 + f 1 6 2 * g 1 2 0 + f 1 6 3 * g 1 3 0 + f 1 6 4 * g 1 4 0 + f 1 6 5 * g 1 5 0 + f 1 6 6 * g 1 6 0 + f 1 6 7 * g 1 7 0 + f 1 6 8 * g 1 8 0 + f 1 6 9 * g 1 9 0 := by
  rw [Matrix.mul_apply, embed_row28_sum f (fun m => embed g m 1)]
  rw [embed_row1_ite, embed_row5_ite, embed_row10_ite, embed_row15_ite, embed_row20_ite, embed_row26_ite, embed_row28_ite, embed_row35_ite, embed_row36_ite, embed_row43_ite]
  rfl

theorem embed_mul_28_5 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 28 5 = f 1 6 0 * g 1 0 1 + f 1 6 1 * g 1 1 1 + f 1 6 2 * g 1 2 1 + f 1 6 3 * g 1 3 1 + f 1 6 4 * g 1 4 1 + f 1 6 5 * g 1 5 1 + f 1 6 6 * g 1 6 1 + f 1 6 7 * g 1 7 1 + f 1 6 8 * g 1 8 1 + f 1 6 9 * g 1 9 1 := by
  rw [Matrix.mul_apply, embed_row28_sum f (fun m => embed g m 5)]
  rw [embed_row1_ite, embed_row5_ite, embed_row10_ite, embed_row15_ite, embed_row20_ite, embed_row26_ite, embed_row28_ite, embed_row35_ite, embed_row36_ite, embed_row43_ite]
  rfl

theorem embed_mul_28_10 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 28 10 = f 1 6 0 * g 1 0 2 + f 1 6 1 * g 1 1 2 + f 1 6 2 * g 1 2 2 + f 1 6 3 * g 1 3 2 + f 1 6 4 * g 1 4 2 + f 1 6 5 * g 1 5 2 + f 1 6 6 * g 1 6 2 + f 1 6 7 * g 1 7 2 + f 1 6 8 * g 1 8 2 + f 1 6 9 * g 1 9 2 := by
  rw [Matrix.mul_apply, embed_row28_sum f (fun m => embed g m 10)]
  rw [embed_row1_ite, embed_row5_ite, embed_row10_ite, embed_row15_ite, embed_row20_ite, embed_row26_ite, embed_row28_ite, embed_row35_ite, embed_row36_ite, embed_row43_ite]
  rfl

theorem embed_mul_28_15 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 28 15 = f 1 6 0 * g 1 0 3 + f 1 6 1 * g 1 1 3 + f 1 6 2 * g 1 2 3 + f 1 6 3 * g 1 3 3 + f 1 6 4 * g 1 4 3 + f 1 6 5 * g 1 5 3 + f 1 6 6 * g 1 6 3 + f 1 6 7 * g 1 7 3 + f 1 6 8 * g 1 8 3 + f 1 6 9 * g 1 9 3 := by
  rw [Matrix.mul_apply, embed_row28_sum f (fun m => embed g m 15)]
  rw [embed_row1_ite, embed_row5_ite, embed_row10_ite, embed_row15_ite, embed_row20_ite, embed_row26_ite, embed_row28_ite, embed_row35_ite, embed_row36_ite, embed_row43_ite]
  rfl

theorem embed_mul_28_20 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 28 20 = f 1 6 0 * g 1 0 4 + f 1 6 1 * g 1 1 4 + f 1 6 2 * g 1 2 4 + f 1 6 3 * g 1 3 4 + f 1 6 4 * g 1 4 4 + f 1 6 5 * g 1 5 4 + f 1 6 6 * g 1 6 4 + f 1 6 7 * g 1 7 4 + f 1 6 8 * g 1 8 4 + f 1 6 9 * g 1 9 4 := by
  rw [Matrix.mul_apply, embed_row28_sum f (fun m => embed g m 20)]
  rw [embed_row1_ite, embed_row5_ite, embed_row10_ite, embed_row15_ite, embed_row20_ite, embed_row26_ite, embed_row28_ite, embed_row35_ite, embed_row36_ite, embed_row43_ite]
  rfl

theorem embed_mul_28_26 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 28 26 = f 1 6 0 * g 1 0 5 + f 1 6 1 * g 1 1 5 + f 1 6 2 * g 1 2 5 + f 1 6 3 * g 1 3 5 + f 1 6 4 * g 1 4 5 + f 1 6 5 * g 1 5 5 + f 1 6 6 * g 1 6 5 + f 1 6 7 * g 1 7 5 + f 1 6 8 * g 1 8 5 + f 1 6 9 * g 1 9 5 := by
  rw [Matrix.mul_apply, embed_row28_sum f (fun m => embed g m 26)]
  rw [embed_row1_ite, embed_row5_ite, embed_row10_ite, embed_row15_ite, embed_row20_ite, embed_row26_ite, embed_row28_ite, embed_row35_ite, embed_row36_ite, embed_row43_ite]
  rfl

theorem embed_mul_28_28 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 28 28 = f 1 6 0 * g 1 0 6 + f 1 6 1 * g 1 1 6 + f 1 6 2 * g 1 2 6 + f 1 6 3 * g 1 3 6 + f 1 6 4 * g 1 4 6 + f 1 6 5 * g 1 5 6 + f 1 6 6 * g 1 6 6 + f 1 6 7 * g 1 7 6 + f 1 6 8 * g 1 8 6 + f 1 6 9 * g 1 9 6 := by
  rw [Matrix.mul_apply, embed_row28_sum f (fun m => embed g m 28)]
  rw [embed_row1_ite, embed_row5_ite, embed_row10_ite, embed_row15_ite, embed_row20_ite, embed_row26_ite, embed_row28_ite, embed_row35_ite, embed_row36_ite, embed_row43_ite]
  rfl

theorem embed_mul_28_35 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 28 35 = f 1 6 0 * g 1 0 7 + f 1 6 1 * g 1 1 7 + f 1 6 2 * g 1 2 7 + f 1 6 3 * g 1 3 7 + f 1 6 4 * g 1 4 7 + f 1 6 5 * g 1 5 7 + f 1 6 6 * g 1 6 7 + f 1 6 7 * g 1 7 7 + f 1 6 8 * g 1 8 7 + f 1 6 9 * g 1 9 7 := by
  rw [Matrix.mul_apply, embed_row28_sum f (fun m => embed g m 35)]
  rw [embed_row1_ite, embed_row5_ite, embed_row10_ite, embed_row15_ite, embed_row20_ite, embed_row26_ite, embed_row28_ite, embed_row35_ite, embed_row36_ite, embed_row43_ite]
  rfl

theorem embed_mul_28_36 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 28 36 = f 1 6 0 * g 1 0 8 + f 1 6 1 * g 1 1 8 + f 1 6 2 * g 1 2 8 + f 1 6 3 * g 1 3 8 + f 1 6 4 * g 1 4 8 + f 1 6 5 * g 1 5 8 + f 1 6 6 * g 1 6 8 + f 1 6 7 * g 1 7 8 + f 1 6 8 * g 1 8 8 + f 1 6 9 * g 1 9 8 := by
  rw [Matrix.mul_apply, embed_row28_sum f (fun m => embed g m 36)]
  rw [embed_row1_ite, embed_row5_ite, embed_row10_ite, embed_row15_ite, embed_row20_ite, embed_row26_ite, embed_row28_ite, embed_row35_ite, embed_row36_ite, embed_row43_ite]
  rfl

theorem embed_mul_28_43 (f g : Fin 8 → ℕ → ℕ → ℝ) :
    (embed f * embed g) 28 43 = f 1 6 0 * g 1 0 9 + f 1 6 1 * g 1 1 9 + f 1 6 2 * g 1 2 9 + f 1 6 3 * g 1 3 9 + f 1 6 4 * g 1 4 9 + f 1 6 5 * g 1 5 9 + f 1 6 6 * g 1 6 9 + f 1 6 7 * g 1 7 9 + f 1 6 8 * g 1 8 9 + f 1 6 9 * g 1 9 9 := by
  rw [Matrix.mul_apply, embed_row28_sum f (fun m => embed g m 43)]
  rw [embed_row1_ite, embed_row5_ite, embed_row10_ite, embed_row15_ite, embed_row20_ite, embed_row26_ite, embed_row28_ite, embed_row35_ite, embed_row36_ite, embed_row43_ite]
  rfl

end CPhysUnit557DenseRows04Polynomial275
