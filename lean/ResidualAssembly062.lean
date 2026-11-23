/-
Packet 062 (parent): bilinear expansion of the residual through the coordinate map, the
row-to-matrix bridge, the per-row mask/off-block consequences of the helper rows, the full
lossless block decomposition on ORIGINAL coordinates, and the conditional sign assembly
(the six larger block sign predicates are listed literally as hypotheses; not full positivity).
-/
import MatrixData062
import Coordinates062
import RowsTwo062
import RowsFour062
import RowsSix062

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWMatrix062

open KWCompact061 KWDensity055 KWDensity057 KWProjector054 KWPicone053


/-- Row function: the pairing of column `i` against the coordinate image of `y`. -/
noncomputable def rowFun062 (h : ℝ) (i : Fin 48) (y : Fin 48 → ℝ) : ℝ :=
  residualPair062 h (column062 i) (toOriginal062 y)

/-! ### Generic finite-sum lemmas -/

theorem sum_swap_aux062 (C : Fin 48 → Fin 48 → ℝ) (y V : Fin 48 → ℝ) :
    ∑ a : Fin 48, (∑ j : Fin 48, C j a * y j) * V a = ∑ j : Fin 48, y j * ∑ a : Fin 48, C j a * V a := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun a _ => by ring))

theorem sum_swap_aux062' (Q : Fin 48 → Fin 48 → ℝ) (y P : Fin 48 → ℝ) :
    ∑ a : Fin 48, (∑ j : Fin 48, y j * Q j a) * P a = ∑ j : Fin 48, y j * ∑ a : Fin 48, Q j a * P a := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun a _ => by ring))

theorem sum_assemble_aux062 (y A : Fin 48 → ℝ) (lam : Fin 3 → ℝ) (B : Fin 3 → Fin 48 → ℝ) :
    ∑ j : Fin 48, y j * A j + ∑ k : Fin 3, lam k * ∑ j : Fin 48, y j * B k j
      = ∑ j : Fin 48, y j * (A j + ∑ k : Fin 3, lam k * B k j) := by
  have e : ∑ k : Fin 3, lam k * ∑ j : Fin 48, y j * B k j = ∑ j : Fin 48, y j * ∑ k : Fin 3, lam k * B k j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
  rw [e, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- The accepted projector is linear through the coordinate map (from its literal definition). -/
theorem project054_toOriginal062 (k : Fin 3) (y : Fin 48 → ℝ) (a : Fin 48) :
    project054 k (toOriginal062 y) a = ∑ j : Fin 48, y j * project054 k (column062 j) a := by
  by_cases hk1 : (k : ℕ) = 1
  · by_cases hpa : paired054 a = true
    · simp only [project054, toOriginal062, hk1, hpa, eq_self_iff_true, ite_true, ite_false, Nat.zero_ne_one, Nat.one_ne_zero, Bool.false_eq_true, mul_zero, Finset.sum_const_zero]
    · simp only [project054, toOriginal062, hk1, hpa, eq_self_iff_true, ite_true, ite_false, Nat.zero_ne_one, Nat.one_ne_zero, Bool.false_eq_true]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  · by_cases hpa : paired054 a = true
    · by_cases hk0 : (k : ℕ) = 0
      · simp only [project054, toOriginal062, hk1, hpa, hk0, eq_self_iff_true, ite_true, ite_false, Nat.zero_ne_one, Nat.one_ne_zero, Bool.false_eq_true]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      · simp only [project054, toOriginal062, hk1, hpa, hk0, eq_self_iff_true, ite_true, ite_false, Nat.zero_ne_one, Nat.one_ne_zero, Bool.false_eq_true]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    · simp only [project054, toOriginal062, hk1, hpa, eq_self_iff_true, ite_true, ite_false, Nat.zero_ne_one, Nat.one_ne_zero, Bool.false_eq_true, mul_zero, Finset.sum_const_zero]

/-- First-argument expansion of the pairing through the coordinate map (no V1 linearity needed). -/
theorem residualPair062_left_linear (h : ℝ) (y w : Fin 48 → ℝ) :
    residualPair062 h (toOriginal062 y) w = ∑ j : Fin 48, y j * residualPair062 h (column062 j) w := by
  unfold residualPair062
  have e2 : ∀ k : Fin 3, ∑ a : Fin 48, project054 k (toOriginal062 y) a * project054 k w a
      = ∑ j : Fin 48, y j * ∑ a : Fin 48, project054 k (column062 j) a * project054 k w a := by
    intro k
    simp only [project054_toOriginal062]
    exact sum_swap_aux062' (fun j a => project054 k (column062 j) a) y (project054 k w)
  simp only [e2]
  simp only [toOriginal062]
  rw [sum_swap_aux062 column062 y (V1055 h (sCurve061 h) w)]
  exact sum_assemble_aux062 y (fun j => ∑ a : Fin 48, column062 j a * V1055 h (sCurve061 h) w a)
    (fun k => lambda053 ((k : ℕ) : ℝ) h)
    (fun k j => ∑ a : Fin 48, project054 k (column062 j) a * project054 k w a)

/-- The residual form on a coordinate image is the y-weighted sum of the row functions. -/
theorem residualForm_toOriginal062 (h : ℝ) (y : Fin 48 → ℝ) :
    residualForm061 h (toOriginal062 y) = ∑ i : Fin 48, y i * rowFun062 h i y := by
  rw [residualForm_eq_pair062, residualPair062_left_linear]
  rfl

/-- Unit transformed vectors map to the columns. -/
theorem toOriginal062_single (j : Fin 48) : toOriginal062 (Pi.single j 1) = column062 j := by
  funext a
  simp [toOriginal062, Pi.single_apply]

/-- Matrix entries are row-function values at unit vectors. -/
theorem Kentry062_eq_rowFun (h : ℝ) (i j : Fin 48) : Kentry062 h i j = rowFun062 h i (Pi.single j 1) := by
  simp only [Kentry062, rowFun062, toOriginal062_single]

/-- Off-block zeros give the plan's literal row action. -/
theorem kentry_row_of_off062 (h : ℝ) (i : Fin 48) (B : Finset (Fin 48))
    (hoff : ∀ j, j ∉ B → Kentry062 h i j = 0) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h i j * y j = ∑ j ∈ B, Kentry062 h i j * y j := by
  symm
  apply Finset.sum_subset (Finset.subset_univ B)
  intro j _ hj
  rw [hoff j hj, zero_mul]

/-! ### Per-row consequences of the helper rows (generated) -/

theorem rowFun_mask062_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 0 (mask062 b y) = if blockOf062 0 = b then rowFun062 h 0 y else 0 := by
  simp only [rowFun062, row062_0 h h0 h1, mask062, blockOf062_0, blockOf062_25, blockOf062_0]
  split_ifs <;> ring
theorem Kentry062_off_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 0)) : Kentry062 h 0 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_0 h h0 h1]
  simp only [blockOf062_0, blockSet062_6, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), mul_zero, add_zero]
theorem kentry_row062_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 0 j * y j = ∑ j ∈ blockSet062 (blockOf062 0), Kentry062 h 0 j * y j :=
  kentry_row_of_off062 h 0 _ (fun j hj => Kentry062_off_0 h h0 h1 j hj) y
theorem Kentry062_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 0 0 = (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_0 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (25 : Fin 48) ≠ 0 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_0_25 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 0 25 = ((5 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_0 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 48) ≠ 25 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 1 (mask062 b y) = if blockOf062 1 = b then rowFun062 h 1 y else 0 := by
  simp only [rowFun062, row062_1 h h0 h1, mask062, blockOf062_1, blockOf062_24, blockOf062_1]
  split_ifs <;> ring
theorem Kentry062_off_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 1)) : Kentry062 h 1 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_1 h h0 h1]
  simp only [blockOf062_1, blockSet062_7, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), mul_zero, add_zero]
theorem kentry_row062_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 1 j * y j = ∑ j ∈ blockSet062 (blockOf062 1), Kentry062 h 1 j * y j :=
  kentry_row_of_off062 h 1 _ (fun j hj => Kentry062_off_1 h h0 h1 j hj) y
theorem Kentry062_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 1 1 = (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_1 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (24 : Fin 48) ≠ 1 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_1_24 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 1 24 = ((-5 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_1 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 48) ≠ 24 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 2 (mask062 b y) = if blockOf062 2 = b then rowFun062 h 2 y else 0 := by
  simp only [rowFun062, row062_2 h h0 h1, mask062, blockOf062_2, blockOf062_12, blockOf062_2]
  split_ifs <;> ring
theorem Kentry062_off_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 2)) : Kentry062 h 2 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_2 h h0 h1]
  simp only [blockOf062_2, blockSet062_0, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n2), mul_zero, add_zero]
theorem kentry_row062_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 2 j * y j = ∑ j ∈ blockSet062 (blockOf062 2), Kentry062 h 2 j * y j :=
  kentry_row_of_off062 h 2 _ (fun j hj => Kentry062_off_2 h h0 h1 j hj) y
theorem Kentry062_2_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 2 2 = (((2 : ℝ) + (4 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_2 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (12 : Fin 48) ≠ 2 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_2_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 2 12 = ((-4 : ℝ) * h ^ 1) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_2 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (2 : Fin 48) ≠ 12 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 3 (mask062 b y) = if blockOf062 3 = b then rowFun062 h 3 y else 0 := by
  simp only [rowFun062, row062_3 h h0 h1, mask062, blockOf062_3, blockOf062_12, blockOf062_29, blockOf062_3]
  split_ifs <;> ring
theorem Kentry062_off_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 3)) : Kentry062 h 3 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_3 h h0 h1]
  simp only [blockOf062_3, blockSet062_0, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n2), Pi.single_eq_of_ne (Ne.symm n4), mul_zero, add_zero]
theorem kentry_row062_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 3 j * y j = ∑ j ∈ blockSet062 (blockOf062 3), Kentry062 h 3 j * y j :=
  kentry_row_of_off062 h 3 _ (fun j hj => Kentry062_off_3 h h0 h1 j hj) y
theorem Kentry062_3_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 3 3 = (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_3 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (12 : Fin 48) ≠ 3 by decide), Pi.single_eq_of_ne (show (29 : Fin 48) ≠ 3 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_3_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 3 12 = (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_3 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (3 : Fin 48) ≠ 12 by decide), Pi.single_eq_of_ne (show (29 : Fin 48) ≠ 12 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_3_29 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 3 29 = ((-5 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_3 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (3 : Fin 48) ≠ 29 by decide), Pi.single_eq_of_ne (show (12 : Fin 48) ≠ 29 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 4 (mask062 b y) = if blockOf062 4 = b then rowFun062 h 4 y else 0 := by
  simp only [rowFun062, row062_4 h h0 h1, mask062, blockOf062_4, blockOf062_14, blockOf062_4]
  split_ifs <;> ring
theorem Kentry062_off_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 4)) : Kentry062 h 4 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_4 h h0 h1]
  simp only [blockOf062_4, blockSet062_1, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n2), mul_zero, add_zero]
theorem kentry_row062_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 4 j * y j = ∑ j ∈ blockSet062 (blockOf062 4), Kentry062 h 4 j * y j :=
  kentry_row_of_off062 h 4 _ (fun j hj => Kentry062_off_4 h h0 h1 j hj) y
theorem Kentry062_4_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 4 4 = (((2 : ℝ) + (4 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_4 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (14 : Fin 48) ≠ 4 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_4_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 4 14 = ((4 : ℝ) * h ^ 1) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_4 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (4 : Fin 48) ≠ 14 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 5 (mask062 b y) = if blockOf062 5 = b then rowFun062 h 5 y else 0 := by
  simp only [rowFun062, row062_5 h h0 h1, mask062, blockOf062_5, blockOf062_14, blockOf062_27, blockOf062_5]
  split_ifs <;> ring
theorem Kentry062_off_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 5)) : Kentry062 h 5 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_5 h h0 h1]
  simp only [blockOf062_5, blockSet062_1, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n2), Pi.single_eq_of_ne (Ne.symm n4), mul_zero, add_zero]
theorem kentry_row062_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 5 j * y j = ∑ j ∈ blockSet062 (blockOf062 5), Kentry062 h 5 j * y j :=
  kentry_row_of_off062 h 5 _ (fun j hj => Kentry062_off_5 h h0 h1 j hj) y
theorem Kentry062_5_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 5 5 = (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_5 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (14 : Fin 48) ≠ 5 by decide), Pi.single_eq_of_ne (show (27 : Fin 48) ≠ 5 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_5_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 5 14 = (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_5 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (5 : Fin 48) ≠ 14 by decide), Pi.single_eq_of_ne (show (27 : Fin 48) ≠ 14 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_5_27 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 5 27 = ((5 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_5 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (5 : Fin 48) ≠ 27 by decide), Pi.single_eq_of_ne (show (14 : Fin 48) ≠ 27 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 6 (mask062 b y) = if blockOf062 6 = b then rowFun062 h 6 y else 0 := by
  simp only [rowFun062, row062_6 h h0 h1, mask062, blockOf062_6, blockOf062_16, blockOf062_18, blockOf062_6]
  split_ifs <;> ring
theorem Kentry062_off_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 6)) : Kentry062 h 6 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_6 h h0 h1]
  simp only [blockOf062_6, blockSet062_2, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n2), mul_zero, add_zero]
theorem kentry_row062_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 6 j * y j = ∑ j ∈ blockSet062 (blockOf062 6), Kentry062 h 6 j * y j :=
  kentry_row_of_off062 h 6 _ (fun j hj => Kentry062_off_6 h h0 h1 j hj) y
theorem Kentry062_6_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 6 6 = (((2 : ℝ) + (4 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_6 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (16 : Fin 48) ≠ 6 by decide), Pi.single_eq_of_ne (show (18 : Fin 48) ≠ 6 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_6_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 6 16 = ((-4 : ℝ) * h ^ 1) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_6 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (6 : Fin 48) ≠ 16 by decide), Pi.single_eq_of_ne (show (18 : Fin 48) ≠ 16 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_6_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 6 18 = (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_6 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (6 : Fin 48) ≠ 18 by decide), Pi.single_eq_of_ne (show (16 : Fin 48) ≠ 18 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 7 (mask062 b y) = if blockOf062 7 = b then rowFun062 h 7 y else 0 := by
  simp only [rowFun062, row062_7 h h0 h1, mask062, blockOf062_7, blockOf062_20, blockOf062_22, blockOf062_7]
  split_ifs <;> ring
theorem Kentry062_off_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 7)) : Kentry062 h 7 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_7 h h0 h1]
  simp only [blockOf062_7, blockSet062_3, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n2), mul_zero, add_zero]
theorem kentry_row062_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 7 j * y j = ∑ j ∈ blockSet062 (blockOf062 7), Kentry062 h 7 j * y j :=
  kentry_row_of_off062 h 7 _ (fun j hj => Kentry062_off_7 h h0 h1 j hj) y
theorem Kentry062_7_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 7 7 = (((2 : ℝ) + (4 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_7 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (20 : Fin 48) ≠ 7 by decide), Pi.single_eq_of_ne (show (22 : Fin 48) ≠ 7 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_7_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 7 20 = ((4 : ℝ) * h ^ 1) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_7 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (7 : Fin 48) ≠ 20 by decide), Pi.single_eq_of_ne (show (22 : Fin 48) ≠ 20 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_7_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 7 22 = (((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_7 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (7 : Fin 48) ≠ 22 by decide), Pi.single_eq_of_ne (show (20 : Fin 48) ≠ 22 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 8 (mask062 b y) = if blockOf062 8 = b then rowFun062 h 8 y else 0 := by
  simp only [rowFun062, row062_8 h h0 h1, mask062, blockOf062_8, blockOf062_35, blockOf062_8]
  split_ifs <;> ring
theorem Kentry062_off_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 8)) : Kentry062 h 8 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_8 h h0 h1]
  simp only [blockOf062_8, blockSet062_8, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), mul_zero, add_zero]
theorem kentry_row062_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 8 j * y j = ∑ j ∈ blockSet062 (blockOf062 8), Kentry062 h 8 j * y j :=
  kentry_row_of_off062 h 8 _ (fun j hj => Kentry062_off_8 h h0 h1 j hj) y
theorem Kentry062_8_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 8 8 = (((4 : ℝ) + (14 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_8 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (35 : Fin 48) ≠ 8 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_8_35 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 8 35 = ((-6 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_8 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (8 : Fin 48) ≠ 35 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 9 (mask062 b y) = if blockOf062 9 = b then rowFun062 h 9 y else 0 := by
  simp only [rowFun062, row062_9 h h0 h1, mask062, blockOf062_9, blockOf062_34, blockOf062_9]
  split_ifs <;> ring
theorem Kentry062_off_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 9)) : Kentry062 h 9 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_9 h h0 h1]
  simp only [blockOf062_9, blockSet062_9, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), mul_zero, add_zero]
theorem kentry_row062_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 9 j * y j = ∑ j ∈ blockSet062 (blockOf062 9), Kentry062 h 9 j * y j :=
  kentry_row_of_off062 h 9 _ (fun j hj => Kentry062_off_9 h h0 h1 j hj) y
theorem Kentry062_9_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 9 9 = (((4 : ℝ) + (22 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_9 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (34 : Fin 48) ≠ 9 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_9_34 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 9 34 = ((14 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_9 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (9 : Fin 48) ≠ 34 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 10 (mask062 b y) = if blockOf062 10 = b then rowFun062 h 10 y else 0 := by
  simp only [rowFun062, row062_10 h h0 h1, mask062, blockOf062_10, blockOf062_33, blockOf062_10]
  split_ifs <;> ring
theorem Kentry062_off_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 10)) : Kentry062 h 10 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_10 h h0 h1]
  simp only [blockOf062_10, blockSet062_10, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), mul_zero, add_zero]
theorem kentry_row062_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 10 j * y j = ∑ j ∈ blockSet062 (blockOf062 10), Kentry062 h 10 j * y j :=
  kentry_row_of_off062 h 10 _ (fun j hj => Kentry062_off_10 h h0 h1 j hj) y
theorem Kentry062_10_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 10 10 = (((4 : ℝ) + (22 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_10 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (33 : Fin 48) ≠ 10 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_10_33 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 10 33 = ((-14 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_10 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (10 : Fin 48) ≠ 33 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 11 (mask062 b y) = if blockOf062 11 = b then rowFun062 h 11 y else 0 := by
  simp only [rowFun062, row062_11 h h0 h1, mask062, blockOf062_11, blockOf062_32, blockOf062_11]
  split_ifs <;> ring
theorem Kentry062_off_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 11)) : Kentry062 h 11 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_11 h h0 h1]
  simp only [blockOf062_11, blockSet062_11, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), mul_zero, add_zero]
theorem kentry_row062_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 11 j * y j = ∑ j ∈ blockSet062 (blockOf062 11), Kentry062 h 11 j * y j :=
  kentry_row_of_off062 h 11 _ (fun j hj => Kentry062_off_11 h h0 h1 j hj) y
theorem Kentry062_11_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 11 11 = (((4 : ℝ) + (14 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_11 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (32 : Fin 48) ≠ 11 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_11_32 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 11 32 = ((6 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_11 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (11 : Fin 48) ≠ 32 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 12 (mask062 b y) = if blockOf062 12 = b then rowFun062 h 12 y else 0 := by
  simp only [rowFun062, row062_12 h h0 h1, mask062, blockOf062_2, blockOf062_3, blockOf062_12, blockOf062_38, blockOf062_12]
  split_ifs <;> ring
theorem Kentry062_off_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 12)) : Kentry062 h 12 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_12 h h0 h1]
  simp only [blockOf062_12, blockSet062_0, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n2), Pi.single_eq_of_ne (Ne.symm n5), mul_zero, add_zero]
theorem kentry_row062_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 12 j * y j = ∑ j ∈ blockSet062 (blockOf062 12), Kentry062 h 12 j * y j :=
  kentry_row_of_off062 h 12 _ (fun j hj => Kentry062_off_12 h h0 h1 j hj) y
theorem Kentry062_12_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 12 2 = ((-4 : ℝ) * h ^ 1) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_12 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (3 : Fin 48) ≠ 2 by decide), Pi.single_eq_of_ne (show (12 : Fin 48) ≠ 2 by decide), Pi.single_eq_of_ne (show (38 : Fin 48) ≠ 2 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_12_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 12 3 = (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_12 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (2 : Fin 48) ≠ 3 by decide), Pi.single_eq_of_ne (show (12 : Fin 48) ≠ 3 by decide), Pi.single_eq_of_ne (show (38 : Fin 48) ≠ 3 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_12_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 12 12 = (((8 : ℝ) + (12 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_12 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (2 : Fin 48) ≠ 12 by decide), Pi.single_eq_of_ne (show (3 : Fin 48) ≠ 12 by decide), Pi.single_eq_of_ne (show (38 : Fin 48) ≠ 12 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_12_38 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 12 38 = ((-4 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_12 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (2 : Fin 48) ≠ 38 by decide), Pi.single_eq_of_ne (show (3 : Fin 48) ≠ 38 by decide), Pi.single_eq_of_ne (show (12 : Fin 48) ≠ 38 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 13 (mask062 b y) = if blockOf062 13 = b then rowFun062 h 13 y else 0 := by
  simp only [rowFun062, row062_13 h h0 h1, mask062, blockOf062_13, blockOf062_39, blockOf062_13]
  split_ifs <;> ring
theorem Kentry062_off_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 13)) : Kentry062 h 13 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_13 h h0 h1]
  simp only [blockOf062_13, blockSet062_12, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), mul_zero, add_zero]
theorem kentry_row062_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 13 j * y j = ∑ j ∈ blockSet062 (blockOf062 13), Kentry062 h 13 j * y j :=
  kentry_row_of_off062 h 13 _ (fun j hj => Kentry062_off_13 h h0 h1 j hj) y
theorem Kentry062_13_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 13 13 = (((20 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_13 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (39 : Fin 48) ≠ 13 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_13_39 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 13 39 = ((-4 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_13 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (13 : Fin 48) ≠ 39 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 14 (mask062 b y) = if blockOf062 14 = b then rowFun062 h 14 y else 0 := by
  simp only [rowFun062, row062_14 h h0 h1, mask062, blockOf062_4, blockOf062_5, blockOf062_14, blockOf062_36, blockOf062_14]
  split_ifs <;> ring
theorem Kentry062_off_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 14)) : Kentry062 h 14 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_14 h h0 h1]
  simp only [blockOf062_14, blockSet062_1, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n2), Pi.single_eq_of_ne (Ne.symm n5), mul_zero, add_zero]
theorem kentry_row062_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 14 j * y j = ∑ j ∈ blockSet062 (blockOf062 14), Kentry062 h 14 j * y j :=
  kentry_row_of_off062 h 14 _ (fun j hj => Kentry062_off_14 h h0 h1 j hj) y
theorem Kentry062_14_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 14 4 = ((4 : ℝ) * h ^ 1) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_14 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (5 : Fin 48) ≠ 4 by decide), Pi.single_eq_of_ne (show (14 : Fin 48) ≠ 4 by decide), Pi.single_eq_of_ne (show (36 : Fin 48) ≠ 4 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_14_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 14 5 = (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_14 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (4 : Fin 48) ≠ 5 by decide), Pi.single_eq_of_ne (show (14 : Fin 48) ≠ 5 by decide), Pi.single_eq_of_ne (show (36 : Fin 48) ≠ 5 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_14_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 14 14 = (((8 : ℝ) + (12 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_14 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (4 : Fin 48) ≠ 14 by decide), Pi.single_eq_of_ne (show (5 : Fin 48) ≠ 14 by decide), Pi.single_eq_of_ne (show (36 : Fin 48) ≠ 14 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_14_36 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 14 36 = ((4 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_14 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (4 : Fin 48) ≠ 36 by decide), Pi.single_eq_of_ne (show (5 : Fin 48) ≠ 36 by decide), Pi.single_eq_of_ne (show (14 : Fin 48) ≠ 36 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 15 (mask062 b y) = if blockOf062 15 = b then rowFun062 h 15 y else 0 := by
  simp only [rowFun062, row062_15 h h0 h1, mask062, blockOf062_15, blockOf062_37, blockOf062_15]
  split_ifs <;> ring
theorem Kentry062_off_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 15)) : Kentry062 h 15 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_15 h h0 h1]
  simp only [blockOf062_15, blockSet062_13, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), mul_zero, add_zero]
theorem kentry_row062_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 15 j * y j = ∑ j ∈ blockSet062 (blockOf062 15), Kentry062 h 15 j * y j :=
  kentry_row_of_off062 h 15 _ (fun j hj => Kentry062_off_15 h h0 h1 j hj) y
theorem Kentry062_15_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 15 15 = (((20 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_15 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (37 : Fin 48) ≠ 15 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_15_37 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 15 37 = ((4 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_15 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (15 : Fin 48) ≠ 37 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 16 (mask062 b y) = if blockOf062 16 = b then rowFun062 h 16 y else 0 := by
  simp only [rowFun062, row062_16 h h0 h1, mask062, blockOf062_6, blockOf062_16, blockOf062_18, blockOf062_44, blockOf062_16]
  split_ifs <;> ring
theorem Kentry062_off_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 16)) : Kentry062 h 16 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_16 h h0 h1]
  simp only [blockOf062_16, blockSet062_2, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n2), Pi.single_eq_of_ne (Ne.symm n4), mul_zero, add_zero]
theorem kentry_row062_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 16 j * y j = ∑ j ∈ blockSet062 (blockOf062 16), Kentry062 h 16 j * y j :=
  kentry_row_of_off062 h 16 _ (fun j hj => Kentry062_off_16 h h0 h1 j hj) y
theorem Kentry062_16_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 16 6 = ((-4 : ℝ) * h ^ 1) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_16 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (16 : Fin 48) ≠ 6 by decide), Pi.single_eq_of_ne (show (18 : Fin 48) ≠ 6 by decide), Pi.single_eq_of_ne (show (44 : Fin 48) ≠ 6 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_16_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 16 16 = (((4 : ℝ) + (16 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_16 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (6 : Fin 48) ≠ 16 by decide), Pi.single_eq_of_ne (show (18 : Fin 48) ≠ 16 by decide), Pi.single_eq_of_ne (show (44 : Fin 48) ≠ 16 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_16_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 16 18 = (((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (-8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_16 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (6 : Fin 48) ≠ 18 by decide), Pi.single_eq_of_ne (show (16 : Fin 48) ≠ 18 by decide), Pi.single_eq_of_ne (show (44 : Fin 48) ≠ 18 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_16_44 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 16 44 = ((4 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_16 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (6 : Fin 48) ≠ 44 by decide), Pi.single_eq_of_ne (show (16 : Fin 48) ≠ 44 by decide), Pi.single_eq_of_ne (show (18 : Fin 48) ≠ 44 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 17 (mask062 b y) = if blockOf062 17 = b then rowFun062 h 17 y else 0 := by
  simp only [rowFun062, row062_17 h h0 h1, mask062, blockOf062_17, blockOf062_19, blockOf062_45, blockOf062_17]
  split_ifs <;> ring
theorem Kentry062_off_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 17)) : Kentry062 h 17 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_17 h h0 h1]
  simp only [blockOf062_17, blockSet062_4, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n2), mul_zero, add_zero]
theorem kentry_row062_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 17 j * y j = ∑ j ∈ blockSet062 (blockOf062 17), Kentry062 h 17 j * y j :=
  kentry_row_of_off062 h 17 _ (fun j hj => Kentry062_off_17 h h0 h1 j hj) y
theorem Kentry062_17_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 17 17 = (((4 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_17 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (19 : Fin 48) ≠ 17 by decide), Pi.single_eq_of_ne (show (45 : Fin 48) ≠ 17 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_17_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 17 19 = (((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_17 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (17 : Fin 48) ≠ 19 by decide), Pi.single_eq_of_ne (show (45 : Fin 48) ≠ 19 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_17_45 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 17 45 = ((4 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_17 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (17 : Fin 48) ≠ 45 by decide), Pi.single_eq_of_ne (show (19 : Fin 48) ≠ 45 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 18 (mask062 b y) = if blockOf062 18 = b then rowFun062 h 18 y else 0 := by
  simp only [rowFun062, row062_18 h h0 h1, mask062, blockOf062_6, blockOf062_16, blockOf062_18, blockOf062_46, blockOf062_18]
  split_ifs <;> ring
theorem Kentry062_off_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 18)) : Kentry062 h 18 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_18 h h0 h1]
  simp only [blockOf062_18, blockSet062_2, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n2), Pi.single_eq_of_ne (Ne.symm n5), mul_zero, add_zero]
theorem kentry_row062_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 18 j * y j = ∑ j ∈ blockSet062 (blockOf062 18), Kentry062 h 18 j * y j :=
  kentry_row_of_off062 h 18 _ (fun j hj => Kentry062_off_18 h h0 h1 j hj) y
theorem Kentry062_18_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 18 6 = (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_18 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (16 : Fin 48) ≠ 6 by decide), Pi.single_eq_of_ne (show (18 : Fin 48) ≠ 6 by decide), Pi.single_eq_of_ne (show (46 : Fin 48) ≠ 6 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_18_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 18 16 = (((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (-8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_18 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (6 : Fin 48) ≠ 16 by decide), Pi.single_eq_of_ne (show (18 : Fin 48) ≠ 16 by decide), Pi.single_eq_of_ne (show (46 : Fin 48) ≠ 16 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_18_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 18 18 = (((8 : ℝ) + (10 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_18 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (6 : Fin 48) ≠ 18 by decide), Pi.single_eq_of_ne (show (16 : Fin 48) ≠ 18 by decide), Pi.single_eq_of_ne (show (46 : Fin 48) ≠ 18 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_18_46 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 18 46 = ((-6 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_18 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (6 : Fin 48) ≠ 46 by decide), Pi.single_eq_of_ne (show (16 : Fin 48) ≠ 46 by decide), Pi.single_eq_of_ne (show (18 : Fin 48) ≠ 46 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 19 (mask062 b y) = if blockOf062 19 = b then rowFun062 h 19 y else 0 := by
  simp only [rowFun062, row062_19 h h0 h1, mask062, blockOf062_17, blockOf062_19, blockOf062_47, blockOf062_19]
  split_ifs <;> ring
theorem Kentry062_off_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 19)) : Kentry062 h 19 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_19 h h0 h1]
  simp only [blockOf062_19, blockSet062_4, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n3), mul_zero, add_zero]
theorem kentry_row062_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 19 j * y j = ∑ j ∈ blockSet062 (blockOf062 19), Kentry062 h 19 j * y j :=
  kentry_row_of_off062 h 19 _ (fun j hj => Kentry062_off_19 h h0 h1 j hj) y
theorem Kentry062_19_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 19 17 = (((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_19 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (19 : Fin 48) ≠ 17 by decide), Pi.single_eq_of_ne (show (47 : Fin 48) ≠ 17 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_19_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 19 19 = (((26 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_19 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (17 : Fin 48) ≠ 19 by decide), Pi.single_eq_of_ne (show (47 : Fin 48) ≠ 19 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_19_47 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 19 47 = ((14 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_19 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (17 : Fin 48) ≠ 47 by decide), Pi.single_eq_of_ne (show (19 : Fin 48) ≠ 47 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 20 (mask062 b y) = if blockOf062 20 = b then rowFun062 h 20 y else 0 := by
  simp only [rowFun062, row062_20 h h0 h1, mask062, blockOf062_7, blockOf062_20, blockOf062_22, blockOf062_40, blockOf062_20]
  split_ifs <;> ring
theorem Kentry062_off_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 20)) : Kentry062 h 20 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_20 h h0 h1]
  simp only [blockOf062_20, blockSet062_3, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n2), Pi.single_eq_of_ne (Ne.symm n4), mul_zero, add_zero]
theorem kentry_row062_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 20 j * y j = ∑ j ∈ blockSet062 (blockOf062 20), Kentry062 h 20 j * y j :=
  kentry_row_of_off062 h 20 _ (fun j hj => Kentry062_off_20 h h0 h1 j hj) y
theorem Kentry062_20_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 20 7 = ((4 : ℝ) * h ^ 1) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_20 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (20 : Fin 48) ≠ 7 by decide), Pi.single_eq_of_ne (show (22 : Fin 48) ≠ 7 by decide), Pi.single_eq_of_ne (show (40 : Fin 48) ≠ 7 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_20_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 20 20 = (((4 : ℝ) + (16 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_20 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (7 : Fin 48) ≠ 20 by decide), Pi.single_eq_of_ne (show (22 : Fin 48) ≠ 20 by decide), Pi.single_eq_of_ne (show (40 : Fin 48) ≠ 20 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_20_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 20 22 = (((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (-8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_20 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (7 : Fin 48) ≠ 22 by decide), Pi.single_eq_of_ne (show (20 : Fin 48) ≠ 22 by decide), Pi.single_eq_of_ne (show (40 : Fin 48) ≠ 22 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_20_40 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 20 40 = ((-4 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_20 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (7 : Fin 48) ≠ 40 by decide), Pi.single_eq_of_ne (show (20 : Fin 48) ≠ 40 by decide), Pi.single_eq_of_ne (show (22 : Fin 48) ≠ 40 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 21 (mask062 b y) = if blockOf062 21 = b then rowFun062 h 21 y else 0 := by
  simp only [rowFun062, row062_21 h h0 h1, mask062, blockOf062_21, blockOf062_23, blockOf062_41, blockOf062_21]
  split_ifs <;> ring
theorem Kentry062_off_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 21)) : Kentry062 h 21 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_21 h h0 h1]
  simp only [blockOf062_21, blockSet062_5, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n2), mul_zero, add_zero]
theorem kentry_row062_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 21 j * y j = ∑ j ∈ blockSet062 (blockOf062 21), Kentry062 h 21 j * y j :=
  kentry_row_of_off062 h 21 _ (fun j hj => Kentry062_off_21 h h0 h1 j hj) y
theorem Kentry062_21_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 21 21 = (((4 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_21 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (23 : Fin 48) ≠ 21 by decide), Pi.single_eq_of_ne (show (41 : Fin 48) ≠ 21 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_21_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 21 23 = (((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_21 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (21 : Fin 48) ≠ 23 by decide), Pi.single_eq_of_ne (show (41 : Fin 48) ≠ 23 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_21_41 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 21 41 = ((-4 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_21 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (21 : Fin 48) ≠ 41 by decide), Pi.single_eq_of_ne (show (23 : Fin 48) ≠ 41 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 22 (mask062 b y) = if blockOf062 22 = b then rowFun062 h 22 y else 0 := by
  simp only [rowFun062, row062_22 h h0 h1, mask062, blockOf062_7, blockOf062_20, blockOf062_22, blockOf062_42, blockOf062_22]
  split_ifs <;> ring
theorem Kentry062_off_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 22)) : Kentry062 h 22 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_22 h h0 h1]
  simp only [blockOf062_22, blockSet062_3, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n2), Pi.single_eq_of_ne (Ne.symm n5), mul_zero, add_zero]
theorem kentry_row062_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 22 j * y j = ∑ j ∈ blockSet062 (blockOf062 22), Kentry062 h 22 j * y j :=
  kentry_row_of_off062 h 22 _ (fun j hj => Kentry062_off_22 h h0 h1 j hj) y
theorem Kentry062_22_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 22 7 = (((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_22 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (20 : Fin 48) ≠ 7 by decide), Pi.single_eq_of_ne (show (22 : Fin 48) ≠ 7 by decide), Pi.single_eq_of_ne (show (42 : Fin 48) ≠ 7 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_22_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 22 20 = (((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (-8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_22 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (7 : Fin 48) ≠ 20 by decide), Pi.single_eq_of_ne (show (22 : Fin 48) ≠ 20 by decide), Pi.single_eq_of_ne (show (42 : Fin 48) ≠ 20 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_22_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 22 22 = (((8 : ℝ) + (10 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_22 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (7 : Fin 48) ≠ 22 by decide), Pi.single_eq_of_ne (show (20 : Fin 48) ≠ 22 by decide), Pi.single_eq_of_ne (show (42 : Fin 48) ≠ 22 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_22_42 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 22 42 = ((6 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_22 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (7 : Fin 48) ≠ 42 by decide), Pi.single_eq_of_ne (show (20 : Fin 48) ≠ 42 by decide), Pi.single_eq_of_ne (show (22 : Fin 48) ≠ 42 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 23 (mask062 b y) = if blockOf062 23 = b then rowFun062 h 23 y else 0 := by
  simp only [rowFun062, row062_23 h h0 h1, mask062, blockOf062_21, blockOf062_23, blockOf062_43, blockOf062_23]
  split_ifs <;> ring
theorem Kentry062_off_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 23)) : Kentry062 h 23 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_23 h h0 h1]
  simp only [blockOf062_23, blockSet062_5, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n3), mul_zero, add_zero]
theorem kentry_row062_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 23 j * y j = ∑ j ∈ blockSet062 (blockOf062 23), Kentry062 h 23 j * y j :=
  kentry_row_of_off062 h 23 _ (fun j hj => Kentry062_off_23 h h0 h1 j hj) y
theorem Kentry062_23_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 23 21 = (((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_23 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (23 : Fin 48) ≠ 21 by decide), Pi.single_eq_of_ne (show (43 : Fin 48) ≠ 21 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_23_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 23 23 = (((26 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_23 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (21 : Fin 48) ≠ 23 by decide), Pi.single_eq_of_ne (show (43 : Fin 48) ≠ 23 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_23_43 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 23 43 = ((-14 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_23 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (21 : Fin 48) ≠ 43 by decide), Pi.single_eq_of_ne (show (23 : Fin 48) ≠ 43 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_24 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 24 (mask062 b y) = if blockOf062 24 = b then rowFun062 h 24 y else 0 := by
  simp only [rowFun062, row062_24 h h0 h1, mask062, blockOf062_1, blockOf062_24, blockOf062_24]
  split_ifs <;> ring
theorem Kentry062_off_24 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 24)) : Kentry062 h 24 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_24 h h0 h1]
  simp only [blockOf062_24, blockSet062_7, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), mul_zero, add_zero]
theorem kentry_row062_24 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 24 j * y j = ∑ j ∈ blockSet062 (blockOf062 24), Kentry062 h 24 j * y j :=
  kentry_row_of_off062 h 24 _ (fun j hj => Kentry062_off_24 h h0 h1 j hj) y
theorem Kentry062_24_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 24 1 = ((-5 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_24 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (24 : Fin 48) ≠ 1 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_24_24 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 24 24 = (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_24 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 48) ≠ 24 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_25 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 25 (mask062 b y) = if blockOf062 25 = b then rowFun062 h 25 y else 0 := by
  simp only [rowFun062, row062_25 h h0 h1, mask062, blockOf062_0, blockOf062_25, blockOf062_25]
  split_ifs <;> ring
theorem Kentry062_off_25 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 25)) : Kentry062 h 25 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_25 h h0 h1]
  simp only [blockOf062_25, blockSet062_6, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), mul_zero, add_zero]
theorem kentry_row062_25 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 25 j * y j = ∑ j ∈ blockSet062 (blockOf062 25), Kentry062 h 25 j * y j :=
  kentry_row_of_off062 h 25 _ (fun j hj => Kentry062_off_25 h h0 h1 j hj) y
theorem Kentry062_25_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 25 0 = ((5 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_25 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (25 : Fin 48) ≠ 0 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_25_25 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 25 25 = (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_25 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 48) ≠ 25 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_26 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 26 (mask062 b y) = if blockOf062 26 = b then rowFun062 h 26 y else 0 := by
  simp only [rowFun062, row062_26 h h0 h1, mask062, blockOf062_26, blockOf062_36, blockOf062_26]
  split_ifs <;> ring
theorem Kentry062_off_26 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 26)) : Kentry062 h 26 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_26 h h0 h1]
  simp only [blockOf062_26, blockSet062_1, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n3), Pi.single_eq_of_ne (Ne.symm n5), mul_zero, add_zero]
theorem kentry_row062_26 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 26 j * y j = ∑ j ∈ blockSet062 (blockOf062 26), Kentry062 h 26 j * y j :=
  kentry_row_of_off062 h 26 _ (fun j hj => Kentry062_off_26 h h0 h1 j hj) y
theorem Kentry062_26_26 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 26 26 = (((2 : ℝ) + (4 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_26 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (36 : Fin 48) ≠ 26 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_26_36 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 26 36 = ((-4 : ℝ) * h ^ 1) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_26 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (26 : Fin 48) ≠ 36 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_27 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 27 (mask062 b y) = if blockOf062 27 = b then rowFun062 h 27 y else 0 := by
  simp only [rowFun062, row062_27 h h0 h1, mask062, blockOf062_5, blockOf062_27, blockOf062_36, blockOf062_27]
  split_ifs <;> ring
theorem Kentry062_off_27 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 27)) : Kentry062 h 27 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_27 h h0 h1]
  simp only [blockOf062_27, blockSet062_1, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n4), Pi.single_eq_of_ne (Ne.symm n5), mul_zero, add_zero]
theorem kentry_row062_27 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 27 j * y j = ∑ j ∈ blockSet062 (blockOf062 27), Kentry062 h 27 j * y j :=
  kentry_row_of_off062 h 27 _ (fun j hj => Kentry062_off_27 h h0 h1 j hj) y
theorem Kentry062_27_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 27 5 = ((5 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_27 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (27 : Fin 48) ≠ 5 by decide), Pi.single_eq_of_ne (show (36 : Fin 48) ≠ 5 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_27_27 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 27 27 = (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_27 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (5 : Fin 48) ≠ 27 by decide), Pi.single_eq_of_ne (show (36 : Fin 48) ≠ 27 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_27_36 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 27 36 = (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_27 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (5 : Fin 48) ≠ 36 by decide), Pi.single_eq_of_ne (show (27 : Fin 48) ≠ 36 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_28 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 28 (mask062 b y) = if blockOf062 28 = b then rowFun062 h 28 y else 0 := by
  simp only [rowFun062, row062_28 h h0 h1, mask062, blockOf062_28, blockOf062_38, blockOf062_28]
  split_ifs <;> ring
theorem Kentry062_off_28 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 28)) : Kentry062 h 28 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_28 h h0 h1]
  simp only [blockOf062_28, blockSet062_0, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n3), Pi.single_eq_of_ne (Ne.symm n5), mul_zero, add_zero]
theorem kentry_row062_28 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 28 j * y j = ∑ j ∈ blockSet062 (blockOf062 28), Kentry062 h 28 j * y j :=
  kentry_row_of_off062 h 28 _ (fun j hj => Kentry062_off_28 h h0 h1 j hj) y
theorem Kentry062_28_28 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 28 28 = (((2 : ℝ) + (4 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_28 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (38 : Fin 48) ≠ 28 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_28_38 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 28 38 = ((4 : ℝ) * h ^ 1) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_28 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (28 : Fin 48) ≠ 38 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_29 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 29 (mask062 b y) = if blockOf062 29 = b then rowFun062 h 29 y else 0 := by
  simp only [rowFun062, row062_29 h h0 h1, mask062, blockOf062_3, blockOf062_29, blockOf062_38, blockOf062_29]
  split_ifs <;> ring
theorem Kentry062_off_29 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 29)) : Kentry062 h 29 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_29 h h0 h1]
  simp only [blockOf062_29, blockSet062_0, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n4), Pi.single_eq_of_ne (Ne.symm n5), mul_zero, add_zero]
theorem kentry_row062_29 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 29 j * y j = ∑ j ∈ blockSet062 (blockOf062 29), Kentry062 h 29 j * y j :=
  kentry_row_of_off062 h 29 _ (fun j hj => Kentry062_off_29 h h0 h1 j hj) y
theorem Kentry062_29_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 29 3 = ((-5 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_29 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (29 : Fin 48) ≠ 3 by decide), Pi.single_eq_of_ne (show (38 : Fin 48) ≠ 3 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_29_29 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 29 29 = (((2 : ℝ) + (5 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_29 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (3 : Fin 48) ≠ 29 by decide), Pi.single_eq_of_ne (show (38 : Fin 48) ≠ 29 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_29_38 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 29 38 = (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_29 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (3 : Fin 48) ≠ 38 by decide), Pi.single_eq_of_ne (show (29 : Fin 48) ≠ 38 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_30 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 30 (mask062 b y) = if blockOf062 30 = b then rowFun062 h 30 y else 0 := by
  simp only [rowFun062, row062_30 h h0 h1, mask062, blockOf062_30, blockOf062_40, blockOf062_42, blockOf062_30]
  split_ifs <;> ring
theorem Kentry062_off_30 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 30)) : Kentry062 h 30 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_30 h h0 h1]
  simp only [blockOf062_30, blockSet062_3, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n3), Pi.single_eq_of_ne (Ne.symm n4), Pi.single_eq_of_ne (Ne.symm n5), mul_zero, add_zero]
theorem kentry_row062_30 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 30 j * y j = ∑ j ∈ blockSet062 (blockOf062 30), Kentry062 h 30 j * y j :=
  kentry_row_of_off062 h 30 _ (fun j hj => Kentry062_off_30 h h0 h1 j hj) y
theorem Kentry062_30_30 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 30 30 = (((2 : ℝ) + (4 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_30 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (40 : Fin 48) ≠ 30 by decide), Pi.single_eq_of_ne (show (42 : Fin 48) ≠ 30 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_30_40 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 30 40 = ((-4 : ℝ) * h ^ 1) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_30 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (30 : Fin 48) ≠ 40 by decide), Pi.single_eq_of_ne (show (42 : Fin 48) ≠ 40 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_30_42 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 30 42 = (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_30 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (30 : Fin 48) ≠ 42 by decide), Pi.single_eq_of_ne (show (40 : Fin 48) ≠ 42 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_31 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 31 (mask062 b y) = if blockOf062 31 = b then rowFun062 h 31 y else 0 := by
  simp only [rowFun062, row062_31 h h0 h1, mask062, blockOf062_31, blockOf062_44, blockOf062_46, blockOf062_31]
  split_ifs <;> ring
theorem Kentry062_off_31 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 31)) : Kentry062 h 31 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_31 h h0 h1]
  simp only [blockOf062_31, blockSet062_2, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n3), Pi.single_eq_of_ne (Ne.symm n4), Pi.single_eq_of_ne (Ne.symm n5), mul_zero, add_zero]
theorem kentry_row062_31 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 31 j * y j = ∑ j ∈ blockSet062 (blockOf062 31), Kentry062 h 31 j * y j :=
  kentry_row_of_off062 h 31 _ (fun j hj => Kentry062_off_31 h h0 h1 j hj) y
theorem Kentry062_31_31 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 31 31 = (((2 : ℝ) + (4 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_31 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (44 : Fin 48) ≠ 31 by decide), Pi.single_eq_of_ne (show (46 : Fin 48) ≠ 31 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_31_44 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 31 44 = ((4 : ℝ) * h ^ 1) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_31 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (31 : Fin 48) ≠ 44 by decide), Pi.single_eq_of_ne (show (46 : Fin 48) ≠ 44 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_31_46 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 31 46 = (((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_31 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (31 : Fin 48) ≠ 46 by decide), Pi.single_eq_of_ne (show (44 : Fin 48) ≠ 46 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_32 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 32 (mask062 b y) = if blockOf062 32 = b then rowFun062 h 32 y else 0 := by
  simp only [rowFun062, row062_32 h h0 h1, mask062, blockOf062_11, blockOf062_32, blockOf062_32]
  split_ifs <;> ring
theorem Kentry062_off_32 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 32)) : Kentry062 h 32 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_32 h h0 h1]
  simp only [blockOf062_32, blockSet062_11, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), mul_zero, add_zero]
theorem kentry_row062_32 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 32 j * y j = ∑ j ∈ blockSet062 (blockOf062 32), Kentry062 h 32 j * y j :=
  kentry_row_of_off062 h 32 _ (fun j hj => Kentry062_off_32 h h0 h1 j hj) y
theorem Kentry062_32_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 32 11 = ((6 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_32 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (32 : Fin 48) ≠ 11 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_32_32 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 32 32 = (((4 : ℝ) + (14 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_32 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (11 : Fin 48) ≠ 32 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_33 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 33 (mask062 b y) = if blockOf062 33 = b then rowFun062 h 33 y else 0 := by
  simp only [rowFun062, row062_33 h h0 h1, mask062, blockOf062_10, blockOf062_33, blockOf062_33]
  split_ifs <;> ring
theorem Kentry062_off_33 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 33)) : Kentry062 h 33 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_33 h h0 h1]
  simp only [blockOf062_33, blockSet062_10, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), mul_zero, add_zero]
theorem kentry_row062_33 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 33 j * y j = ∑ j ∈ blockSet062 (blockOf062 33), Kentry062 h 33 j * y j :=
  kentry_row_of_off062 h 33 _ (fun j hj => Kentry062_off_33 h h0 h1 j hj) y
theorem Kentry062_33_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 33 10 = ((-14 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_33 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (33 : Fin 48) ≠ 10 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_33_33 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 33 33 = (((4 : ℝ) + (22 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_33 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (10 : Fin 48) ≠ 33 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_34 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 34 (mask062 b y) = if blockOf062 34 = b then rowFun062 h 34 y else 0 := by
  simp only [rowFun062, row062_34 h h0 h1, mask062, blockOf062_9, blockOf062_34, blockOf062_34]
  split_ifs <;> ring
theorem Kentry062_off_34 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 34)) : Kentry062 h 34 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_34 h h0 h1]
  simp only [blockOf062_34, blockSet062_9, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), mul_zero, add_zero]
theorem kentry_row062_34 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 34 j * y j = ∑ j ∈ blockSet062 (blockOf062 34), Kentry062 h 34 j * y j :=
  kentry_row_of_off062 h 34 _ (fun j hj => Kentry062_off_34 h h0 h1 j hj) y
theorem Kentry062_34_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 34 9 = ((14 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_34 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (34 : Fin 48) ≠ 9 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_34_34 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 34 34 = (((4 : ℝ) + (22 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_34 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (9 : Fin 48) ≠ 34 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_35 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 35 (mask062 b y) = if blockOf062 35 = b then rowFun062 h 35 y else 0 := by
  simp only [rowFun062, row062_35 h h0 h1, mask062, blockOf062_8, blockOf062_35, blockOf062_35]
  split_ifs <;> ring
theorem Kentry062_off_35 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 35)) : Kentry062 h 35 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_35 h h0 h1]
  simp only [blockOf062_35, blockSet062_8, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), mul_zero, add_zero]
theorem kentry_row062_35 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 35 j * y j = ∑ j ∈ blockSet062 (blockOf062 35), Kentry062 h 35 j * y j :=
  kentry_row_of_off062 h 35 _ (fun j hj => Kentry062_off_35 h h0 h1 j hj) y
theorem Kentry062_35_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 35 8 = ((-6 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_35 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (35 : Fin 48) ≠ 8 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_35_35 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 35 35 = (((4 : ℝ) + (14 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_35 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (8 : Fin 48) ≠ 35 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_36 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 36 (mask062 b y) = if blockOf062 36 = b then rowFun062 h 36 y else 0 := by
  simp only [rowFun062, row062_36 h h0 h1, mask062, blockOf062_14, blockOf062_26, blockOf062_27, blockOf062_36, blockOf062_36]
  split_ifs <;> ring
theorem Kentry062_off_36 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 36)) : Kentry062 h 36 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_36 h h0 h1]
  simp only [blockOf062_36, blockSet062_1, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n2), Pi.single_eq_of_ne (Ne.symm n3), Pi.single_eq_of_ne (Ne.symm n4), Pi.single_eq_of_ne (Ne.symm n5), mul_zero, add_zero]
theorem kentry_row062_36 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 36 j * y j = ∑ j ∈ blockSet062 (blockOf062 36), Kentry062 h 36 j * y j :=
  kentry_row_of_off062 h 36 _ (fun j hj => Kentry062_off_36 h h0 h1 j hj) y
theorem Kentry062_36_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 36 14 = ((4 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_36 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (26 : Fin 48) ≠ 14 by decide), Pi.single_eq_of_ne (show (27 : Fin 48) ≠ 14 by decide), Pi.single_eq_of_ne (show (36 : Fin 48) ≠ 14 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_36_26 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 36 26 = ((-4 : ℝ) * h ^ 1) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_36 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (14 : Fin 48) ≠ 26 by decide), Pi.single_eq_of_ne (show (27 : Fin 48) ≠ 26 by decide), Pi.single_eq_of_ne (show (36 : Fin 48) ≠ 26 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_36_27 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 36 27 = (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_36 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (14 : Fin 48) ≠ 27 by decide), Pi.single_eq_of_ne (show (26 : Fin 48) ≠ 27 by decide), Pi.single_eq_of_ne (show (36 : Fin 48) ≠ 27 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_36_36 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 36 36 = (((8 : ℝ) + (12 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_36 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (14 : Fin 48) ≠ 36 by decide), Pi.single_eq_of_ne (show (26 : Fin 48) ≠ 36 by decide), Pi.single_eq_of_ne (show (27 : Fin 48) ≠ 36 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_37 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 37 (mask062 b y) = if blockOf062 37 = b then rowFun062 h 37 y else 0 := by
  simp only [rowFun062, row062_37 h h0 h1, mask062, blockOf062_15, blockOf062_37, blockOf062_37]
  split_ifs <;> ring
theorem Kentry062_off_37 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 37)) : Kentry062 h 37 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_37 h h0 h1]
  simp only [blockOf062_37, blockSet062_13, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), mul_zero, add_zero]
theorem kentry_row062_37 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 37 j * y j = ∑ j ∈ blockSet062 (blockOf062 37), Kentry062 h 37 j * y j :=
  kentry_row_of_off062 h 37 _ (fun j hj => Kentry062_off_37 h h0 h1 j hj) y
theorem Kentry062_37_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 37 15 = ((4 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_37 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (37 : Fin 48) ≠ 15 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_37_37 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 37 37 = (((20 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_37 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (15 : Fin 48) ≠ 37 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_38 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 38 (mask062 b y) = if blockOf062 38 = b then rowFun062 h 38 y else 0 := by
  simp only [rowFun062, row062_38 h h0 h1, mask062, blockOf062_12, blockOf062_28, blockOf062_29, blockOf062_38, blockOf062_38]
  split_ifs <;> ring
theorem Kentry062_off_38 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 38)) : Kentry062 h 38 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_38 h h0 h1]
  simp only [blockOf062_38, blockSet062_0, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n2), Pi.single_eq_of_ne (Ne.symm n3), Pi.single_eq_of_ne (Ne.symm n4), Pi.single_eq_of_ne (Ne.symm n5), mul_zero, add_zero]
theorem kentry_row062_38 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 38 j * y j = ∑ j ∈ blockSet062 (blockOf062 38), Kentry062 h 38 j * y j :=
  kentry_row_of_off062 h 38 _ (fun j hj => Kentry062_off_38 h h0 h1 j hj) y
theorem Kentry062_38_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 38 12 = ((-4 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_38 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (28 : Fin 48) ≠ 12 by decide), Pi.single_eq_of_ne (show (29 : Fin 48) ≠ 12 by decide), Pi.single_eq_of_ne (show (38 : Fin 48) ≠ 12 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_38_28 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 38 28 = ((4 : ℝ) * h ^ 1) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_38 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (12 : Fin 48) ≠ 28 by decide), Pi.single_eq_of_ne (show (29 : Fin 48) ≠ 28 by decide), Pi.single_eq_of_ne (show (38 : Fin 48) ≠ 28 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_38_29 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 38 29 = (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_38 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (12 : Fin 48) ≠ 29 by decide), Pi.single_eq_of_ne (show (28 : Fin 48) ≠ 29 by decide), Pi.single_eq_of_ne (show (38 : Fin 48) ≠ 29 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_38_38 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 38 38 = (((8 : ℝ) + (12 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_38 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (12 : Fin 48) ≠ 38 by decide), Pi.single_eq_of_ne (show (28 : Fin 48) ≠ 38 by decide), Pi.single_eq_of_ne (show (29 : Fin 48) ≠ 38 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_39 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 39 (mask062 b y) = if blockOf062 39 = b then rowFun062 h 39 y else 0 := by
  simp only [rowFun062, row062_39 h h0 h1, mask062, blockOf062_13, blockOf062_39, blockOf062_39]
  split_ifs <;> ring
theorem Kentry062_off_39 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 39)) : Kentry062 h 39 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_39 h h0 h1]
  simp only [blockOf062_39, blockSet062_12, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n1), mul_zero, add_zero]
theorem kentry_row062_39 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 39 j * y j = ∑ j ∈ blockSet062 (blockOf062 39), Kentry062 h 39 j * y j :=
  kentry_row_of_off062 h 39 _ (fun j hj => Kentry062_off_39 h h0 h1 j hj) y
theorem Kentry062_39_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 39 13 = ((-4 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_39 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (39 : Fin 48) ≠ 13 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_39_39 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 39 39 = (((20 : ℝ) * h ^ 2) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_39 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (13 : Fin 48) ≠ 39 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_40 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 40 (mask062 b y) = if blockOf062 40 = b then rowFun062 h 40 y else 0 := by
  simp only [rowFun062, row062_40 h h0 h1, mask062, blockOf062_20, blockOf062_30, blockOf062_40, blockOf062_42, blockOf062_40]
  split_ifs <;> ring
theorem Kentry062_off_40 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 40)) : Kentry062 h 40 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_40 h h0 h1]
  simp only [blockOf062_40, blockSet062_3, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n3), Pi.single_eq_of_ne (Ne.symm n4), Pi.single_eq_of_ne (Ne.symm n5), mul_zero, add_zero]
theorem kentry_row062_40 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 40 j * y j = ∑ j ∈ blockSet062 (blockOf062 40), Kentry062 h 40 j * y j :=
  kentry_row_of_off062 h 40 _ (fun j hj => Kentry062_off_40 h h0 h1 j hj) y
theorem Kentry062_40_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 40 20 = ((-4 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_40 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (30 : Fin 48) ≠ 20 by decide), Pi.single_eq_of_ne (show (40 : Fin 48) ≠ 20 by decide), Pi.single_eq_of_ne (show (42 : Fin 48) ≠ 20 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_40_30 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 40 30 = ((-4 : ℝ) * h ^ 1) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_40 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (20 : Fin 48) ≠ 30 by decide), Pi.single_eq_of_ne (show (40 : Fin 48) ≠ 30 by decide), Pi.single_eq_of_ne (show (42 : Fin 48) ≠ 30 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_40_40 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 40 40 = (((4 : ℝ) + (16 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_40 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (20 : Fin 48) ≠ 40 by decide), Pi.single_eq_of_ne (show (30 : Fin 48) ≠ 40 by decide), Pi.single_eq_of_ne (show (42 : Fin 48) ≠ 40 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_40_42 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 40 42 = (((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (-8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_40 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (20 : Fin 48) ≠ 42 by decide), Pi.single_eq_of_ne (show (30 : Fin 48) ≠ 42 by decide), Pi.single_eq_of_ne (show (40 : Fin 48) ≠ 42 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_41 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 41 (mask062 b y) = if blockOf062 41 = b then rowFun062 h 41 y else 0 := by
  simp only [rowFun062, row062_41 h h0 h1, mask062, blockOf062_21, blockOf062_41, blockOf062_43, blockOf062_41]
  split_ifs <;> ring
theorem Kentry062_off_41 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 41)) : Kentry062 h 41 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_41 h h0 h1]
  simp only [blockOf062_41, blockSet062_5, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n2), Pi.single_eq_of_ne (Ne.symm n3), mul_zero, add_zero]
theorem kentry_row062_41 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 41 j * y j = ∑ j ∈ blockSet062 (blockOf062 41), Kentry062 h 41 j * y j :=
  kentry_row_of_off062 h 41 _ (fun j hj => Kentry062_off_41 h h0 h1 j hj) y
theorem Kentry062_41_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 41 21 = ((-4 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_41 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (41 : Fin 48) ≠ 21 by decide), Pi.single_eq_of_ne (show (43 : Fin 48) ≠ 21 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_41_41 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 41 41 = (((4 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_41 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (21 : Fin 48) ≠ 41 by decide), Pi.single_eq_of_ne (show (43 : Fin 48) ≠ 41 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_41_43 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 41 43 = (((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_41 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (21 : Fin 48) ≠ 43 by decide), Pi.single_eq_of_ne (show (41 : Fin 48) ≠ 43 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_42 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 42 (mask062 b y) = if blockOf062 42 = b then rowFun062 h 42 y else 0 := by
  simp only [rowFun062, row062_42 h h0 h1, mask062, blockOf062_22, blockOf062_30, blockOf062_40, blockOf062_42, blockOf062_42]
  split_ifs <;> ring
theorem Kentry062_off_42 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 42)) : Kentry062 h 42 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_42 h h0 h1]
  simp only [blockOf062_42, blockSet062_3, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n2), Pi.single_eq_of_ne (Ne.symm n3), Pi.single_eq_of_ne (Ne.symm n4), Pi.single_eq_of_ne (Ne.symm n5), mul_zero, add_zero]
theorem kentry_row062_42 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 42 j * y j = ∑ j ∈ blockSet062 (blockOf062 42), Kentry062 h 42 j * y j :=
  kentry_row_of_off062 h 42 _ (fun j hj => Kentry062_off_42 h h0 h1 j hj) y
theorem Kentry062_42_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 42 22 = ((6 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_42 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (30 : Fin 48) ≠ 22 by decide), Pi.single_eq_of_ne (show (40 : Fin 48) ≠ 22 by decide), Pi.single_eq_of_ne (show (42 : Fin 48) ≠ 22 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_42_30 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 42 30 = (((4 : ℝ) * sCurve061 h ^ 1 + (4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_42 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (22 : Fin 48) ≠ 30 by decide), Pi.single_eq_of_ne (show (40 : Fin 48) ≠ 30 by decide), Pi.single_eq_of_ne (show (42 : Fin 48) ≠ 30 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_42_40 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 42 40 = (((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (-8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_42 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (22 : Fin 48) ≠ 40 by decide), Pi.single_eq_of_ne (show (30 : Fin 48) ≠ 40 by decide), Pi.single_eq_of_ne (show (42 : Fin 48) ≠ 40 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_42_42 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 42 42 = (((8 : ℝ) + (10 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_42 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (22 : Fin 48) ≠ 42 by decide), Pi.single_eq_of_ne (show (30 : Fin 48) ≠ 42 by decide), Pi.single_eq_of_ne (show (40 : Fin 48) ≠ 42 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_43 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 43 (mask062 b y) = if blockOf062 43 = b then rowFun062 h 43 y else 0 := by
  simp only [rowFun062, row062_43 h h0 h1, mask062, blockOf062_23, blockOf062_41, blockOf062_43, blockOf062_43]
  split_ifs <;> ring
theorem Kentry062_off_43 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 43)) : Kentry062 h 43 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_43 h h0 h1]
  simp only [blockOf062_43, blockSet062_5, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n2), Pi.single_eq_of_ne (Ne.symm n3), mul_zero, add_zero]
theorem kentry_row062_43 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 43 j * y j = ∑ j ∈ blockSet062 (blockOf062 43), Kentry062 h 43 j * y j :=
  kentry_row_of_off062 h 43 _ (fun j hj => Kentry062_off_43 h h0 h1 j hj) y
theorem Kentry062_43_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 43 23 = ((-14 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_43 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (41 : Fin 48) ≠ 23 by decide), Pi.single_eq_of_ne (show (43 : Fin 48) ≠ 23 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_43_41 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 43 41 = (((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_43 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (23 : Fin 48) ≠ 41 by decide), Pi.single_eq_of_ne (show (43 : Fin 48) ≠ 41 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_43_43 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 43 43 = (((26 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_43 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (23 : Fin 48) ≠ 43 by decide), Pi.single_eq_of_ne (show (41 : Fin 48) ≠ 43 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_44 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 44 (mask062 b y) = if blockOf062 44 = b then rowFun062 h 44 y else 0 := by
  simp only [rowFun062, row062_44 h h0 h1, mask062, blockOf062_16, blockOf062_31, blockOf062_44, blockOf062_46, blockOf062_44]
  split_ifs <;> ring
theorem Kentry062_off_44 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 44)) : Kentry062 h 44 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_44 h h0 h1]
  simp only [blockOf062_44, blockSet062_2, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n3), Pi.single_eq_of_ne (Ne.symm n4), Pi.single_eq_of_ne (Ne.symm n5), mul_zero, add_zero]
theorem kentry_row062_44 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 44 j * y j = ∑ j ∈ blockSet062 (blockOf062 44), Kentry062 h 44 j * y j :=
  kentry_row_of_off062 h 44 _ (fun j hj => Kentry062_off_44 h h0 h1 j hj) y
theorem Kentry062_44_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 44 16 = ((4 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_44 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (31 : Fin 48) ≠ 16 by decide), Pi.single_eq_of_ne (show (44 : Fin 48) ≠ 16 by decide), Pi.single_eq_of_ne (show (46 : Fin 48) ≠ 16 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_44_31 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 44 31 = ((4 : ℝ) * h ^ 1) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_44 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (16 : Fin 48) ≠ 31 by decide), Pi.single_eq_of_ne (show (44 : Fin 48) ≠ 31 by decide), Pi.single_eq_of_ne (show (46 : Fin 48) ≠ 31 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_44_44 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 44 44 = (((4 : ℝ) + (16 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_44 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (16 : Fin 48) ≠ 44 by decide), Pi.single_eq_of_ne (show (31 : Fin 48) ≠ 44 by decide), Pi.single_eq_of_ne (show (46 : Fin 48) ≠ 44 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_44_46 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 44 46 = (((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (-8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_44 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (16 : Fin 48) ≠ 46 by decide), Pi.single_eq_of_ne (show (31 : Fin 48) ≠ 46 by decide), Pi.single_eq_of_ne (show (44 : Fin 48) ≠ 46 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_45 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 45 (mask062 b y) = if blockOf062 45 = b then rowFun062 h 45 y else 0 := by
  simp only [rowFun062, row062_45 h h0 h1, mask062, blockOf062_17, blockOf062_45, blockOf062_47, blockOf062_45]
  split_ifs <;> ring
theorem Kentry062_off_45 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 45)) : Kentry062 h 45 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_45 h h0 h1]
  simp only [blockOf062_45, blockSet062_4, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n0), Pi.single_eq_of_ne (Ne.symm n2), Pi.single_eq_of_ne (Ne.symm n3), mul_zero, add_zero]
theorem kentry_row062_45 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 45 j * y j = ∑ j ∈ blockSet062 (blockOf062 45), Kentry062 h 45 j * y j :=
  kentry_row_of_off062 h 45 _ (fun j hj => Kentry062_off_45 h h0 h1 j hj) y
theorem Kentry062_45_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 45 17 = ((4 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_45 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (45 : Fin 48) ≠ 17 by decide), Pi.single_eq_of_ne (show (47 : Fin 48) ≠ 17 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_45_45 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 45 45 = (((4 : ℝ) + (16 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_45 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (17 : Fin 48) ≠ 45 by decide), Pi.single_eq_of_ne (show (47 : Fin 48) ≠ 45 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_45_47 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 45 47 = (((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_45 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (17 : Fin 48) ≠ 47 by decide), Pi.single_eq_of_ne (show (45 : Fin 48) ≠ 47 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_46 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 46 (mask062 b y) = if blockOf062 46 = b then rowFun062 h 46 y else 0 := by
  simp only [rowFun062, row062_46 h h0 h1, mask062, blockOf062_18, blockOf062_31, blockOf062_44, blockOf062_46, blockOf062_46]
  split_ifs <;> ring
theorem Kentry062_off_46 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 46)) : Kentry062 h 46 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_46 h h0 h1]
  simp only [blockOf062_46, blockSet062_2, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n2), Pi.single_eq_of_ne (Ne.symm n3), Pi.single_eq_of_ne (Ne.symm n4), Pi.single_eq_of_ne (Ne.symm n5), mul_zero, add_zero]
theorem kentry_row062_46 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 46 j * y j = ∑ j ∈ blockSet062 (blockOf062 46), Kentry062 h 46 j * y j :=
  kentry_row_of_off062 h 46 _ (fun j hj => Kentry062_off_46 h h0 h1 j hj) y
theorem Kentry062_46_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 46 18 = ((-6 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_46 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (31 : Fin 48) ≠ 18 by decide), Pi.single_eq_of_ne (show (44 : Fin 48) ≠ 18 by decide), Pi.single_eq_of_ne (show (46 : Fin 48) ≠ 18 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_46_31 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 46 31 = (((-4 : ℝ) * sCurve061 h ^ 1 + (-4 : ℝ) * h ^ 2 * sCurve061 h ^ 1) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_46 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (18 : Fin 48) ≠ 31 by decide), Pi.single_eq_of_ne (show (44 : Fin 48) ≠ 31 by decide), Pi.single_eq_of_ne (show (46 : Fin 48) ≠ 31 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_46_44 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 46 44 = (((8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (-8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_46 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (18 : Fin 48) ≠ 44 by decide), Pi.single_eq_of_ne (show (31 : Fin 48) ≠ 44 by decide), Pi.single_eq_of_ne (show (46 : Fin 48) ≠ 44 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_46_46 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 46 46 = (((8 : ℝ) + (10 : ℝ) * h ^ 2 + (8 : ℝ) * h ^ 4) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_46 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (18 : Fin 48) ≠ 46 by decide), Pi.single_eq_of_ne (show (31 : Fin 48) ≠ 46 by decide), Pi.single_eq_of_ne (show (44 : Fin 48) ≠ 46 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem rowFun_mask062_47 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (b : Fin 14) (y : Fin 48 → ℝ) :
    rowFun062 h 47 (mask062 b y) = if blockOf062 47 = b then rowFun062 h 47 y else 0 := by
  simp only [rowFun062, row062_47 h h0 h1, mask062, blockOf062_19, blockOf062_45, blockOf062_47, blockOf062_47]
  split_ifs <;> ring
theorem Kentry062_off_47 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (j : Fin 48)
    (hj : j ∉ blockSet062 (blockOf062 47)) : Kentry062 h 47 j = 0 := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_47 h h0 h1]
  simp only [blockOf062_47, blockSet062_4, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨n0, n1, n2, n3⟩ := hj
  simp only [Pi.single_eq_of_ne (Ne.symm n1), Pi.single_eq_of_ne (Ne.symm n2), Pi.single_eq_of_ne (Ne.symm n3), mul_zero, add_zero]
theorem kentry_row062_47 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 48 → ℝ) :
    ∑ j : Fin 48, Kentry062 h 47 j * y j = ∑ j ∈ blockSet062 (blockOf062 47), Kentry062 h 47 j * y j :=
  kentry_row_of_off062 h 47 _ (fun j hj => Kentry062_off_47 h h0 h1 j hj) y
theorem Kentry062_47_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 47 19 = ((14 : ℝ)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_47 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (45 : Fin 48) ≠ 19 by decide), Pi.single_eq_of_ne (show (47 : Fin 48) ≠ 19 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_47_45 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 47 45 = (((-8 : ℝ) * h ^ 3 * sCurve061 h ^ 1 + (8 : ℝ) * h ^ 5 * sCurve061 h ^ 1) / (h ^ 2 * sCurve061 h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_47 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (19 : Fin 48) ≠ 45 by decide), Pi.single_eq_of_ne (show (47 : Fin 48) ≠ 45 by decide), mul_one, mul_zero, add_zero, zero_add]
theorem Kentry062_47_47 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : Kentry062 h 47 47 = (((26 : ℝ) * h ^ 2 + (-8 : ℝ) * h ^ 4) / (h ^ 2)) := by
  rw [Kentry062_eq_rowFun, rowFun062, row062_47 h h0 h1]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (19 : Fin 48) ≠ 47 by decide), Pi.single_eq_of_ne (show (45 : Fin 48) ≠ 47 by decide), mul_one, mul_zero, add_zero, zero_add]

/-- All 48 mask properties. -/
theorem rowFun_mask062_all (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ i : Fin 48, ∀ (b : Fin 14) (y : Fin 48 → ℝ),
      rowFun062 h i (mask062 b y) = if blockOf062 i = b then rowFun062 h i y else 0 :=
  fin48_forall062 (P := fun i => ∀ (b : Fin 14) (y : Fin 48 → ℝ), rowFun062 h i (mask062 b y) = if blockOf062 i = b then rowFun062 h i y else 0) (rowFun_mask062_0 h h0 h1) (rowFun_mask062_1 h h0 h1) (rowFun_mask062_2 h h0 h1) (rowFun_mask062_3 h h0 h1) (rowFun_mask062_4 h h0 h1) (rowFun_mask062_5 h h0 h1) (rowFun_mask062_6 h h0 h1) (rowFun_mask062_7 h h0 h1) (rowFun_mask062_8 h h0 h1) (rowFun_mask062_9 h h0 h1) (rowFun_mask062_10 h h0 h1) (rowFun_mask062_11 h h0 h1) (rowFun_mask062_12 h h0 h1) (rowFun_mask062_13 h h0 h1) (rowFun_mask062_14 h h0 h1) (rowFun_mask062_15 h h0 h1) (rowFun_mask062_16 h h0 h1) (rowFun_mask062_17 h h0 h1) (rowFun_mask062_18 h h0 h1) (rowFun_mask062_19 h h0 h1) (rowFun_mask062_20 h h0 h1) (rowFun_mask062_21 h h0 h1) (rowFun_mask062_22 h h0 h1) (rowFun_mask062_23 h h0 h1) (rowFun_mask062_24 h h0 h1) (rowFun_mask062_25 h h0 h1) (rowFun_mask062_26 h h0 h1) (rowFun_mask062_27 h h0 h1) (rowFun_mask062_28 h h0 h1) (rowFun_mask062_29 h h0 h1) (rowFun_mask062_30 h h0 h1) (rowFun_mask062_31 h h0 h1) (rowFun_mask062_32 h h0 h1) (rowFun_mask062_33 h h0 h1) (rowFun_mask062_34 h h0 h1) (rowFun_mask062_35 h h0 h1) (rowFun_mask062_36 h h0 h1) (rowFun_mask062_37 h h0 h1) (rowFun_mask062_38 h h0 h1) (rowFun_mask062_39 h h0 h1) (rowFun_mask062_40 h h0 h1) (rowFun_mask062_41 h h0 h1) (rowFun_mask062_42 h h0 h1) (rowFun_mask062_43 h h0 h1) (rowFun_mask062_44 h h0 h1) (rowFun_mask062_45 h h0 h1) (rowFun_mask062_46 h h0 h1) (rowFun_mask062_47 h h0 h1)

/-- PRIMARY TARGET.  Lossless block decomposition of the residual form on ORIGINAL coordinates. -/
theorem residual_block_decomposition062 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (x : Fin 48 → ℝ) :
    residualForm061 h x = ∑ b : Fin 14,
      residualForm061 h (toOriginal062 (mask062 b (toCoordinates062 x))) := by
  have hx : x = toOriginal062 (toCoordinates062 x) := (toOriginal_toCoordinates062 x).symm
  conv_lhs => rw [hx]
  generalize toCoordinates062 x = y
  simp only [residualForm_toOriginal062]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [rowFun_mask062_all h h0 h1 i, mask062]
  rw [Finset.sum_eq_single (blockOf062 i)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro habs
    exact absurd (Finset.mem_univ _) habs

/-- Partition coverage: every transformed index lies in exactly its listed block. -/
theorem blockSet062_mem (j : Fin 48) (b : Fin 14) : j ∈ blockSet062 b ↔ blockOf062 j = b := by
  revert b; revert j; decide

/-- Conditional sign assembly.  The six larger block sign predicates are hypotheses, listed
literally; the eight small signs are supplied by `SignsTwo062`.  Not full positivity. -/
theorem residual_nonneg_of_block_signs062 (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (hsix : ∀ b : Fin 14, (b : ℕ) < 4 → ∀ y : Fin 48 → ℝ, 0 ≤ residualForm061 h (toOriginal062 (mask062 b y)))
    (hfour : ∀ b : Fin 14, 4 ≤ (b : ℕ) → (b : ℕ) < 6 → ∀ y : Fin 48 → ℝ, 0 ≤ residualForm061 h (toOriginal062 (mask062 b y)))
    (htwo : ∀ b : Fin 14, 6 ≤ (b : ℕ) → ∀ y : Fin 48 → ℝ, 0 ≤ residualForm061 h (toOriginal062 (mask062 b y)))
    (x : Fin 48 → ℝ) : 0 ≤ residualForm061 h x := by
  rw [residual_block_decomposition062 h h0 h1 x]
  apply Finset.sum_nonneg
  intro b _
  rcases lt_or_le (b : ℕ) 4 with hb | hb
  · exact hsix b hb _
  · rcases lt_or_le (b : ℕ) 6 with hb' | hb'
    · exact hfour b hb hb' _
    · exact htwo b hb' _

end KWMatrix062
