import CPhysLow074Mode3Rows08_09PortAlgebra240
import Cert074
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows08_09Clearing240
noncomputable def idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]
noncomputable def tab : Fin 8 → B557.Raw3 := ![B074.Q_n3g0, B074.Q_n3g1, B074.Q_n3g2, B074.Q_n3g3, B074.Q_n3g4, B074.Q_n3g5, B074.Q_n3g6, B074.Q_n3g7]
noncomputable def Q (z : ℝ) : Matrix (Fin 48) (Fin 48) ℝ := fun i j =>
  ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
    B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z
  else 0

theorem Q_8_0 (z : ℝ) : Q z 8 0 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_1 (z : ℝ) : Q z 8 1 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_2 (z : ℝ) : Q z 8 2 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_3 (z : ℝ) : Q z 8 3 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_4 (z : ℝ) : Q z 8 4 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_5 (z : ℝ) : Q z 8 5 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_6 (z : ℝ) : Q z 8 6 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_7 (z : ℝ) : Q z 8 7 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_8_8 : B557.pget B074.Q_n3g6 0 0 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by decide +kernel
theorem Q_8_8 (z : ℝ) : Q z 8 8 = B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z := by
  unfold Q
  rw [Finset.sum_eq_single (6 : Fin 8)]
  · have hm : (8 : Fin 48).val ∈ idx 6 ∧ (8 : Fin 48).val ∈ idx 6 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (6 : Fin 8)).idxOf (8 : Fin 48).val = 0 := rfl
    have hc : (idx (6 : Fin 8)).idxOf (8 : Fin 48).val = 0 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g6 0 0) z = _
    rw [pg_8_8]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_8_9 (z : ℝ) : Q z 8 9 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_10 (z : ℝ) : Q z 8 10 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_11 (z : ℝ) : Q z 8 11 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_12 (z : ℝ) : Q z 8 12 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_13 (z : ℝ) : Q z 8 13 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_14 (z : ℝ) : Q z 8 14 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_15 (z : ℝ) : Q z 8 15 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_16 (z : ℝ) : Q z 8 16 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_17 (z : ℝ) : Q z 8 17 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_18 (z : ℝ) : Q z 8 18 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_19 (z : ℝ) : Q z 8 19 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_20 (z : ℝ) : Q z 8 20 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_21 (z : ℝ) : Q z 8 21 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_8_22 : B557.pget B074.Q_n3g6 0 1 = [0, 0, 288, 0, 576, 0, -800, 0, -128, 0, -800, 0, 576, 0, 288, 0, 0] := by decide +kernel
theorem Q_8_22 (z : ℝ) : Q z 8 22 = B557.pev [0, 0, 288, 0, 576, 0, -800, 0, -128, 0, -800, 0, 576, 0, 288, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (6 : Fin 8)]
  · have hm : (8 : Fin 48).val ∈ idx 6 ∧ (22 : Fin 48).val ∈ idx 6 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (6 : Fin 8)).idxOf (8 : Fin 48).val = 0 := rfl
    have hc : (idx (6 : Fin 8)).idxOf (22 : Fin 48).val = 1 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g6 0 1) z = _
    rw [pg_8_22]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_8_23 (z : ℝ) : Q z 8 23 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_24 (z : ℝ) : Q z 8 24 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_25 (z : ℝ) : Q z 8 25 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_26 (z : ℝ) : Q z 8 26 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_27 (z : ℝ) : Q z 8 27 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_28 (z : ℝ) : Q z 8 28 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_29 (z : ℝ) : Q z 8 29 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_30 (z : ℝ) : Q z 8 30 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_8_31 : B557.pget B074.Q_n3g6 0 2 = [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] := by decide +kernel
theorem Q_8_31 (z : ℝ) : Q z 8 31 = B557.pev [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (6 : Fin 8)]
  · have hm : (8 : Fin 48).val ∈ idx 6 ∧ (31 : Fin 48).val ∈ idx 6 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (6 : Fin 8)).idxOf (8 : Fin 48).val = 0 := rfl
    have hc : (idx (6 : Fin 8)).idxOf (31 : Fin 48).val = 2 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g6 0 2) z = _
    rw [pg_8_31]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_8_32 (z : ℝ) : Q z 8 32 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_33 (z : ℝ) : Q z 8 33 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_34 (z : ℝ) : Q z 8 34 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_35 (z : ℝ) : Q z 8 35 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_36 (z : ℝ) : Q z 8 36 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_37 (z : ℝ) : Q z 8 37 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_38 (z : ℝ) : Q z 8 38 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_39 (z : ℝ) : Q z 8 39 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_40 (z : ℝ) : Q z 8 40 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_41 (z : ℝ) : Q z 8 41 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_42 (z : ℝ) : Q z 8 42 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_43 (z : ℝ) : Q z 8 43 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_44 (z : ℝ) : Q z 8 44 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_45 (z : ℝ) : Q z 8 45 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_8_46 (z : ℝ) : Q z 8 46 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_8_47 : B557.pget B074.Q_n3g6 0 3 = [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] := by decide +kernel
theorem Q_8_47 (z : ℝ) : Q z 8 47 = B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (6 : Fin 8)]
  · have hm : (8 : Fin 48).val ∈ idx 6 ∧ (47 : Fin 48).val ∈ idx 6 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (6 : Fin 8)).idxOf (8 : Fin 48).val = 0 := rfl
    have hc : (idx (6 : Fin 8)).idxOf (47 : Fin 48).val = 3 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g6 0 3) z = _
    rw [pg_8_47]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_32_0 (z : ℝ) : Q z 32 0 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_1 (z : ℝ) : Q z 32 1 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_2 (z : ℝ) : Q z 32 2 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_3 (z : ℝ) : Q z 32 3 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_4 (z : ℝ) : Q z 32 4 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_5 (z : ℝ) : Q z 32 5 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_6 (z : ℝ) : Q z 32 6 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_32_7 : B557.pget B074.Q_n3g5 2 0 = [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] := by decide +kernel
theorem Q_32_7 (z : ℝ) : Q z 32 7 = B557.pev [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (5 : Fin 8)]
  · have hm : (32 : Fin 48).val ∈ idx 5 ∧ (7 : Fin 48).val ∈ idx 5 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (5 : Fin 8)).idxOf (32 : Fin 48).val = 2 := rfl
    have hc : (idx (5 : Fin 8)).idxOf (7 : Fin 48).val = 0 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g5 2 0) z = _
    rw [pg_32_7]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_32_8 (z : ℝ) : Q z 32 8 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_9 (z : ℝ) : Q z 32 9 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_10 (z : ℝ) : Q z 32 10 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_11 (z : ℝ) : Q z 32 11 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_12 (z : ℝ) : Q z 32 12 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_13 (z : ℝ) : Q z 32 13 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_14 (z : ℝ) : Q z 32 14 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_15 (z : ℝ) : Q z 32 15 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_16 (z : ℝ) : Q z 32 16 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_17 (z : ℝ) : Q z 32 17 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_18 (z : ℝ) : Q z 32 18 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_19 (z : ℝ) : Q z 32 19 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_20 (z : ℝ) : Q z 32 20 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_21 (z : ℝ) : Q z 32 21 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_22 (z : ℝ) : Q z 32 22 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_32_23 : B557.pget B074.Q_n3g5 2 1 = [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] := by decide +kernel
theorem Q_32_23 (z : ℝ) : Q z 32 23 = B557.pev [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (5 : Fin 8)]
  · have hm : (32 : Fin 48).val ∈ idx 5 ∧ (23 : Fin 48).val ∈ idx 5 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (5 : Fin 8)).idxOf (32 : Fin 48).val = 2 := rfl
    have hc : (idx (5 : Fin 8)).idxOf (23 : Fin 48).val = 1 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g5 2 1) z = _
    rw [pg_32_23]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_32_24 (z : ℝ) : Q z 32 24 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_25 (z : ℝ) : Q z 32 25 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_26 (z : ℝ) : Q z 32 26 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_27 (z : ℝ) : Q z 32 27 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_28 (z : ℝ) : Q z 32 28 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_29 (z : ℝ) : Q z 32 29 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_30 (z : ℝ) : Q z 32 30 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_31 (z : ℝ) : Q z 32 31 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_32_32 : B557.pget B074.Q_n3g5 2 2 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by decide +kernel
theorem Q_32_32 (z : ℝ) : Q z 32 32 = B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z := by
  unfold Q
  rw [Finset.sum_eq_single (5 : Fin 8)]
  · have hm : (32 : Fin 48).val ∈ idx 5 ∧ (32 : Fin 48).val ∈ idx 5 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (5 : Fin 8)).idxOf (32 : Fin 48).val = 2 := rfl
    have hc : (idx (5 : Fin 8)).idxOf (32 : Fin 48).val = 2 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g5 2 2) z = _
    rw [pg_32_32]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_32_33 (z : ℝ) : Q z 32 33 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_34 (z : ℝ) : Q z 32 34 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_35 (z : ℝ) : Q z 32 35 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_36 (z : ℝ) : Q z 32 36 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_37 (z : ℝ) : Q z 32 37 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_38 (z : ℝ) : Q z 32 38 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_39 (z : ℝ) : Q z 32 39 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_40 (z : ℝ) : Q z 32 40 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_41 (z : ℝ) : Q z 32 41 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_42 (z : ℝ) : Q z 32 42 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_43 (z : ℝ) : Q z 32 43 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_44 (z : ℝ) : Q z 32 44 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_32_45 (z : ℝ) : Q z 32 45 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_32_46 : B557.pget B074.Q_n3g5 2 3 = [0, 0, 288, 0, 576, 0, -800, 0, -128, 0, -800, 0, 576, 0, 288, 0, 0] := by decide +kernel
theorem Q_32_46 (z : ℝ) : Q z 32 46 = B557.pev [0, 0, 288, 0, 576, 0, -800, 0, -128, 0, -800, 0, 576, 0, 288, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (5 : Fin 8)]
  · have hm : (32 : Fin 48).val ∈ idx 5 ∧ (46 : Fin 48).val ∈ idx 5 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (5 : Fin 8)).idxOf (32 : Fin 48).val = 2 := rfl
    have hc : (idx (5 : Fin 8)).idxOf (46 : Fin 48).val = 3 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g5 2 3) z = _
    rw [pg_32_46]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_32_47 (z : ℝ) : Q z 32 47 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_9_0 : B557.pget B074.Q_n3g0 1 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem Q_9_0 (z : ℝ) : Q z 9 0 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (9 : Fin 48).val ∈ idx 0 ∧ (0 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (9 : Fin 48).val = 1 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (0 : Fin 48).val = 0 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 1 0) z = _
    rw [pg_9_0]
  · intro bb hbb hne
    fin_cases bb
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_9_1 (z : ℝ) : Q z 9 1 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_2 (z : ℝ) : Q z 9 2 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_3 (z : ℝ) : Q z 9 3 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_4 (z : ℝ) : Q z 9 4 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_5 (z : ℝ) : Q z 9 5 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_6 (z : ℝ) : Q z 9 6 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_7 (z : ℝ) : Q z 9 7 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_8 (z : ℝ) : Q z 9 8 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_9_9 : B557.pget B074.Q_n3g0 1 1 = [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] := by decide +kernel
theorem Q_9_9 (z : ℝ) : Q z 9 9 = B557.pev [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (9 : Fin 48).val ∈ idx 0 ∧ (9 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (9 : Fin 48).val = 1 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (9 : Fin 48).val = 1 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 1 1) z = _
    rw [pg_9_9]
  · intro bb hbb hne
    fin_cases bb
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_9_10 (z : ℝ) : Q z 9 10 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_11 (z : ℝ) : Q z 9 11 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_12 (z : ℝ) : Q z 9 12 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_13 (z : ℝ) : Q z 9 13 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_9_14 : B557.pget B074.Q_n3g0 1 2 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by decide +kernel
theorem Q_9_14 (z : ℝ) : Q z 9 14 = B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (9 : Fin 48).val ∈ idx 0 ∧ (14 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (9 : Fin 48).val = 1 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (14 : Fin 48).val = 2 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 1 2) z = _
    rw [pg_9_14]
  · intro bb hbb hne
    fin_cases bb
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_9_15 (z : ℝ) : Q z 9 15 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_9_16 : B557.pget B074.Q_n3g0 1 3 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by decide +kernel
theorem Q_9_16 (z : ℝ) : Q z 9 16 = B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (9 : Fin 48).val ∈ idx 0 ∧ (16 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (9 : Fin 48).val = 1 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (16 : Fin 48).val = 3 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 1 3) z = _
    rw [pg_9_16]
  · intro bb hbb hne
    fin_cases bb
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_9_17 (z : ℝ) : Q z 9 17 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_18 (z : ℝ) : Q z 9 18 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_19 (z : ℝ) : Q z 9 19 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_20 (z : ℝ) : Q z 9 20 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_21 (z : ℝ) : Q z 9 21 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_22 (z : ℝ) : Q z 9 22 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_23 (z : ℝ) : Q z 9 23 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_24 (z : ℝ) : Q z 9 24 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_25 (z : ℝ) : Q z 9 25 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_26 (z : ℝ) : Q z 9 26 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_9_27 : B557.pget B074.Q_n3g0 1 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem Q_9_27 (z : ℝ) : Q z 9 27 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (9 : Fin 48).val ∈ idx 0 ∧ (27 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (9 : Fin 48).val = 1 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (27 : Fin 48).val = 4 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 1 4) z = _
    rw [pg_9_27]
  · intro bb hbb hne
    fin_cases bb
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_9_28 (z : ℝ) : Q z 9 28 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_29 (z : ℝ) : Q z 9 29 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_30 (z : ℝ) : Q z 9 30 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_31 (z : ℝ) : Q z 9 31 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_32 (z : ℝ) : Q z 9 32 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_33 (z : ℝ) : Q z 9 33 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_34 (z : ℝ) : Q z 9 34 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_35 (z : ℝ) : Q z 9 35 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_36 (z : ℝ) : Q z 9 36 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_9_37 : B557.pget B074.Q_n3g0 1 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem Q_9_37 (z : ℝ) : Q z 9 37 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (9 : Fin 48).val ∈ idx 0 ∧ (37 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (9 : Fin 48).val = 1 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (37 : Fin 48).val = 5 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 1 5) z = _
    rw [pg_9_37]
  · intro bb hbb hne
    fin_cases bb
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_9_38 (z : ℝ) : Q z 9 38 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_39 (z : ℝ) : Q z 9 39 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_40 (z : ℝ) : Q z 9 40 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_9_41 : B557.pget B074.Q_n3g0 1 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem Q_9_41 (z : ℝ) : Q z 9 41 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (9 : Fin 48).val ∈ idx 0 ∧ (41 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (9 : Fin 48).val = 1 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (41 : Fin 48).val = 6 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 1 6) z = _
    rw [pg_9_41]
  · intro bb hbb hne
    fin_cases bb
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem pg_9_42 : B557.pget B074.Q_n3g0 1 7 = [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] := by decide +kernel
theorem Q_9_42 (z : ℝ) : Q z 9 42 = B557.pev [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (9 : Fin 48).val ∈ idx 0 ∧ (42 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (9 : Fin 48).val = 1 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (42 : Fin 48).val = 7 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 1 7) z = _
    rw [pg_9_42]
  · intro bb hbb hne
    fin_cases bb
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_9_43 (z : ℝ) : Q z 9 43 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_44 (z : ℝ) : Q z 9 44 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_45 (z : ℝ) : Q z 9 45 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_46 (z : ℝ) : Q z 9 46 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_9_47 (z : ℝ) : Q z 9 47 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_0 (z : ℝ) : Q z 33 0 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_1 (z : ℝ) : Q z 33 1 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_2 (z : ℝ) : Q z 33 2 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_33_3 : B557.pget B074.Q_n3g3 5 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem Q_33_3 (z : ℝ) : Q z 33 3 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (33 : Fin 48).val ∈ idx 3 ∧ (3 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (33 : Fin 48).val = 5 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (3 : Fin 48).val = 0 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 5 0) z = _
    rw [pg_33_3]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_33_4 (z : ℝ) : Q z 33 4 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_5 (z : ℝ) : Q z 33 5 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_6 (z : ℝ) : Q z 33 6 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_7 (z : ℝ) : Q z 33 7 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_8 (z : ℝ) : Q z 33 8 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_9 (z : ℝ) : Q z 33 9 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_10 (z : ℝ) : Q z 33 10 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_11 (z : ℝ) : Q z 33 11 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_12 (z : ℝ) : Q z 33 12 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_33_13 : B557.pget B074.Q_n3g3 5 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem Q_33_13 (z : ℝ) : Q z 33 13 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (33 : Fin 48).val ∈ idx 3 ∧ (13 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (33 : Fin 48).val = 5 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (13 : Fin 48).val = 1 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 5 1) z = _
    rw [pg_33_13]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_33_14 (z : ℝ) : Q z 33 14 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_15 (z : ℝ) : Q z 33 15 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_16 (z : ℝ) : Q z 33 16 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_33_17 : B557.pget B074.Q_n3g3 5 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem Q_33_17 (z : ℝ) : Q z 33 17 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (33 : Fin 48).val ∈ idx 3 ∧ (17 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (33 : Fin 48).val = 5 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (17 : Fin 48).val = 2 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 5 2) z = _
    rw [pg_33_17]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem pg_33_18 : B557.pget B074.Q_n3g3 5 3 = [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] := by decide +kernel
theorem Q_33_18 (z : ℝ) : Q z 33 18 = B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (33 : Fin 48).val ∈ idx 3 ∧ (18 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (33 : Fin 48).val = 5 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (18 : Fin 48).val = 3 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 5 3) z = _
    rw [pg_33_18]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_33_19 (z : ℝ) : Q z 33 19 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_20 (z : ℝ) : Q z 33 20 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_21 (z : ℝ) : Q z 33 21 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_22 (z : ℝ) : Q z 33 22 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_23 (z : ℝ) : Q z 33 23 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_33_24 : B557.pget B074.Q_n3g3 5 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem Q_33_24 (z : ℝ) : Q z 33 24 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (33 : Fin 48).val ∈ idx 3 ∧ (24 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (33 : Fin 48).val = 5 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (24 : Fin 48).val = 4 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 5 4) z = _
    rw [pg_33_24]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_33_25 (z : ℝ) : Q z 33 25 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_26 (z : ℝ) : Q z 33 26 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_27 (z : ℝ) : Q z 33 27 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_28 (z : ℝ) : Q z 33 28 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_29 (z : ℝ) : Q z 33 29 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_30 (z : ℝ) : Q z 33 30 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_31 (z : ℝ) : Q z 33 31 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_32 (z : ℝ) : Q z 33 32 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_33_33 : B557.pget B074.Q_n3g3 5 5 = [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] := by decide +kernel
theorem Q_33_33 (z : ℝ) : Q z 33 33 = B557.pev [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (33 : Fin 48).val ∈ idx 3 ∧ (33 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (33 : Fin 48).val = 5 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (33 : Fin 48).val = 5 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 5 5) z = _
    rw [pg_33_33]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_33_34 (z : ℝ) : Q z 33 34 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_35 (z : ℝ) : Q z 33 35 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_36 (z : ℝ) : Q z 33 36 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_37 (z : ℝ) : Q z 33 37 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_33_38 : B557.pget B074.Q_n3g3 5 6 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by decide +kernel
theorem Q_33_38 (z : ℝ) : Q z 33 38 = B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (33 : Fin 48).val ∈ idx 3 ∧ (38 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (33 : Fin 48).val = 5 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (38 : Fin 48).val = 6 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 5 6) z = _
    rw [pg_33_38]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_33_39 (z : ℝ) : Q z 33 39 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem pg_33_40 : B557.pget B074.Q_n3g3 5 7 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by decide +kernel
theorem Q_33_40 (z : ℝ) : Q z 33 40 = B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (33 : Fin 48).val ∈ idx 3 ∧ (40 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (33 : Fin 48).val = 5 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (40 : Fin 48).val = 7 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 5 7) z = _
    rw [pg_33_40]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem Q_33_41 (z : ℝ) : Q z 33 41 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_42 (z : ℝ) : Q z 33 42 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_43 (z : ℝ) : Q z 33 43 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_44 (z : ℝ) : Q z 33 44 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_45 (z : ℝ) : Q z 33 45 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_46 (z : ℝ) : Q z 33 46 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)

theorem Q_33_47 (z : ℝ) : Q z 33 47 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
end CPhysLow074Mode3Rows08_09Clearing240
