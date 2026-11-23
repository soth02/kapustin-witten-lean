import CPhysLow074Mode3Rows18_19Algebra240
import Cert074
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows18_19Clearing240
noncomputable def idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]
noncomputable def tab : Fin 8 → B557.Raw3 := ![B074.Q_n3g0, B074.Q_n3g1, B074.Q_n3g2, B074.Q_n3g3, B074.Q_n3g4, B074.Q_n3g5, B074.Q_n3g6, B074.Q_n3g7]
noncomputable def Q (z : ℝ) : Matrix (Fin 48) (Fin 48) ℝ := fun i j =>
  ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
    B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z
  else 0
theorem pg_18_3 : B557.pget B074.Q_n3g3 3 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_18_13 : B557.pget B074.Q_n3g3 3 1 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by decide +kernel
theorem pg_18_17 : B557.pget B074.Q_n3g3 3 2 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by decide +kernel
theorem pg_18_18 : B557.pget B074.Q_n3g3 3 3 = [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] := by decide +kernel
theorem pg_18_24 : B557.pget B074.Q_n3g3 3 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_18_33 : B557.pget B074.Q_n3g3 3 5 = [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] := by decide +kernel
theorem pg_18_38 : B557.pget B074.Q_n3g3 3 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_18_40 : B557.pget B074.Q_n3g3 3 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem Q_18_0 (z : ℝ) : Q z 18 0 = B557.pev [0] z := by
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
theorem Q_18_1 (z : ℝ) : Q z 18 1 = B557.pev [0] z := by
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
theorem Q_18_2 (z : ℝ) : Q z 18 2 = B557.pev [0] z := by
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
theorem Q_18_3 (z : ℝ) : Q z 18 3 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (18 : Fin 48).val ∈ idx 3 ∧ (3 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (18 : Fin 48).val = 3 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (3 : Fin 48).val = 0 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 3 0) z = _
    rw [pg_18_3]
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
theorem Q_18_4 (z : ℝ) : Q z 18 4 = B557.pev [0] z := by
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
theorem Q_18_5 (z : ℝ) : Q z 18 5 = B557.pev [0] z := by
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
theorem Q_18_6 (z : ℝ) : Q z 18 6 = B557.pev [0] z := by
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
theorem Q_18_7 (z : ℝ) : Q z 18 7 = B557.pev [0] z := by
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
theorem Q_18_8 (z : ℝ) : Q z 18 8 = B557.pev [0] z := by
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
theorem Q_18_9 (z : ℝ) : Q z 18 9 = B557.pev [0] z := by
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
theorem Q_18_10 (z : ℝ) : Q z 18 10 = B557.pev [0] z := by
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
theorem Q_18_11 (z : ℝ) : Q z 18 11 = B557.pev [0] z := by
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
theorem Q_18_12 (z : ℝ) : Q z 18 12 = B557.pev [0] z := by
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
theorem Q_18_13 (z : ℝ) : Q z 18 13 = B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (18 : Fin 48).val ∈ idx 3 ∧ (13 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (18 : Fin 48).val = 3 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (13 : Fin 48).val = 1 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 3 1) z = _
    rw [pg_18_13]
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
theorem Q_18_14 (z : ℝ) : Q z 18 14 = B557.pev [0] z := by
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
theorem Q_18_15 (z : ℝ) : Q z 18 15 = B557.pev [0] z := by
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
theorem Q_18_16 (z : ℝ) : Q z 18 16 = B557.pev [0] z := by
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
theorem Q_18_17 (z : ℝ) : Q z 18 17 = B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (18 : Fin 48).val ∈ idx 3 ∧ (17 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (18 : Fin 48).val = 3 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (17 : Fin 48).val = 2 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 3 2) z = _
    rw [pg_18_17]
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
theorem Q_18_18 (z : ℝ) : Q z 18 18 = B557.pev [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (18 : Fin 48).val ∈ idx 3 ∧ (18 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (18 : Fin 48).val = 3 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (18 : Fin 48).val = 3 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 3 3) z = _
    rw [pg_18_18]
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
theorem Q_18_19 (z : ℝ) : Q z 18 19 = B557.pev [0] z := by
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
theorem Q_18_20 (z : ℝ) : Q z 18 20 = B557.pev [0] z := by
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
theorem Q_18_21 (z : ℝ) : Q z 18 21 = B557.pev [0] z := by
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
theorem Q_18_22 (z : ℝ) : Q z 18 22 = B557.pev [0] z := by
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
theorem Q_18_23 (z : ℝ) : Q z 18 23 = B557.pev [0] z := by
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
theorem Q_18_24 (z : ℝ) : Q z 18 24 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (18 : Fin 48).val ∈ idx 3 ∧ (24 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (18 : Fin 48).val = 3 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (24 : Fin 48).val = 4 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 3 4) z = _
    rw [pg_18_24]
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
theorem Q_18_25 (z : ℝ) : Q z 18 25 = B557.pev [0] z := by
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
theorem Q_18_26 (z : ℝ) : Q z 18 26 = B557.pev [0] z := by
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
theorem Q_18_27 (z : ℝ) : Q z 18 27 = B557.pev [0] z := by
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
theorem Q_18_28 (z : ℝ) : Q z 18 28 = B557.pev [0] z := by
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
theorem Q_18_29 (z : ℝ) : Q z 18 29 = B557.pev [0] z := by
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
theorem Q_18_30 (z : ℝ) : Q z 18 30 = B557.pev [0] z := by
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
theorem Q_18_31 (z : ℝ) : Q z 18 31 = B557.pev [0] z := by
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
theorem Q_18_32 (z : ℝ) : Q z 18 32 = B557.pev [0] z := by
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
theorem Q_18_33 (z : ℝ) : Q z 18 33 = B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (18 : Fin 48).val ∈ idx 3 ∧ (33 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (18 : Fin 48).val = 3 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (33 : Fin 48).val = 5 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 3 5) z = _
    rw [pg_18_33]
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
theorem Q_18_34 (z : ℝ) : Q z 18 34 = B557.pev [0] z := by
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
theorem Q_18_35 (z : ℝ) : Q z 18 35 = B557.pev [0] z := by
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
theorem Q_18_36 (z : ℝ) : Q z 18 36 = B557.pev [0] z := by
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
theorem Q_18_37 (z : ℝ) : Q z 18 37 = B557.pev [0] z := by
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
theorem Q_18_38 (z : ℝ) : Q z 18 38 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (18 : Fin 48).val ∈ idx 3 ∧ (38 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (18 : Fin 48).val = 3 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (38 : Fin 48).val = 6 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 3 6) z = _
    rw [pg_18_38]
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
theorem Q_18_39 (z : ℝ) : Q z 18 39 = B557.pev [0] z := by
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
theorem Q_18_40 (z : ℝ) : Q z 18 40 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (18 : Fin 48).val ∈ idx 3 ∧ (40 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (18 : Fin 48).val = 3 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (40 : Fin 48).val = 7 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 3 7) z = _
    rw [pg_18_40]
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
theorem Q_18_41 (z : ℝ) : Q z 18 41 = B557.pev [0] z := by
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
theorem Q_18_42 (z : ℝ) : Q z 18 42 = B557.pev [0] z := by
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
theorem Q_18_43 (z : ℝ) : Q z 18 43 = B557.pev [0] z := by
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
theorem Q_18_44 (z : ℝ) : Q z 18 44 = B557.pev [0] z := by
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
theorem Q_18_45 (z : ℝ) : Q z 18 45 = B557.pev [0] z := by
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
theorem Q_18_46 (z : ℝ) : Q z 18 46 = B557.pev [0] z := by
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
theorem Q_18_47 (z : ℝ) : Q z 18 47 = B557.pev [0] z := by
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
theorem pg_19_2 : B557.pget B074.Q_n3g2 4 0 = [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] := by decide +kernel
theorem pg_19_4 : B557.pget B074.Q_n3g2 4 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_19_11 : B557.pget B074.Q_n3g2 4 2 = [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] := by decide +kernel
theorem pg_19_12 : B557.pget B074.Q_n3g2 4 3 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by decide +kernel
theorem pg_19_19 : B557.pget B074.Q_n3g2 4 4 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by decide +kernel
theorem pg_19_25 : B557.pget B074.Q_n3g2 4 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_19_29 : B557.pget B074.Q_n3g2 4 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_19_34 : B557.pget B074.Q_n3g2 4 7 = [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] := by decide +kernel
theorem pg_19_39 : B557.pget B074.Q_n3g2 4 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_19_44 : B557.pget B074.Q_n3g2 4 9 = [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] := by decide +kernel
theorem Q_19_0 (z : ℝ) : Q z 19 0 = B557.pev [0] z := by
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
theorem Q_19_1 (z : ℝ) : Q z 19 1 = B557.pev [0] z := by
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
theorem Q_19_2 (z : ℝ) : Q z 19 2 = B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (19 : Fin 48).val ∈ idx 2 ∧ (2 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (19 : Fin 48).val = 4 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (2 : Fin 48).val = 0 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 4 0) z = _
    rw [pg_19_2]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_19_3 (z : ℝ) : Q z 19 3 = B557.pev [0] z := by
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
theorem Q_19_4 (z : ℝ) : Q z 19 4 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (19 : Fin 48).val ∈ idx 2 ∧ (4 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (19 : Fin 48).val = 4 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (4 : Fin 48).val = 1 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 4 1) z = _
    rw [pg_19_4]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_19_5 (z : ℝ) : Q z 19 5 = B557.pev [0] z := by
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
theorem Q_19_6 (z : ℝ) : Q z 19 6 = B557.pev [0] z := by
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
theorem Q_19_7 (z : ℝ) : Q z 19 7 = B557.pev [0] z := by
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
theorem Q_19_8 (z : ℝ) : Q z 19 8 = B557.pev [0] z := by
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
theorem Q_19_9 (z : ℝ) : Q z 19 9 = B557.pev [0] z := by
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
theorem Q_19_10 (z : ℝ) : Q z 19 10 = B557.pev [0] z := by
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
theorem Q_19_11 (z : ℝ) : Q z 19 11 = B557.pev [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (19 : Fin 48).val ∈ idx 2 ∧ (11 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (19 : Fin 48).val = 4 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (11 : Fin 48).val = 2 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 4 2) z = _
    rw [pg_19_11]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_19_12 (z : ℝ) : Q z 19 12 = B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (19 : Fin 48).val ∈ idx 2 ∧ (12 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (19 : Fin 48).val = 4 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (12 : Fin 48).val = 3 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 4 3) z = _
    rw [pg_19_12]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_19_13 (z : ℝ) : Q z 19 13 = B557.pev [0] z := by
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
theorem Q_19_14 (z : ℝ) : Q z 19 14 = B557.pev [0] z := by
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
theorem Q_19_15 (z : ℝ) : Q z 19 15 = B557.pev [0] z := by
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
theorem Q_19_16 (z : ℝ) : Q z 19 16 = B557.pev [0] z := by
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
theorem Q_19_17 (z : ℝ) : Q z 19 17 = B557.pev [0] z := by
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
theorem Q_19_18 (z : ℝ) : Q z 19 18 = B557.pev [0] z := by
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
theorem Q_19_19 (z : ℝ) : Q z 19 19 = B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (19 : Fin 48).val ∈ idx 2 ∧ (19 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (19 : Fin 48).val = 4 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (19 : Fin 48).val = 4 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 4 4) z = _
    rw [pg_19_19]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_19_20 (z : ℝ) : Q z 19 20 = B557.pev [0] z := by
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
theorem Q_19_21 (z : ℝ) : Q z 19 21 = B557.pev [0] z := by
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
theorem Q_19_22 (z : ℝ) : Q z 19 22 = B557.pev [0] z := by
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
theorem Q_19_23 (z : ℝ) : Q z 19 23 = B557.pev [0] z := by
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
theorem Q_19_24 (z : ℝ) : Q z 19 24 = B557.pev [0] z := by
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
theorem Q_19_25 (z : ℝ) : Q z 19 25 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (19 : Fin 48).val ∈ idx 2 ∧ (25 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (19 : Fin 48).val = 4 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (25 : Fin 48).val = 5 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 4 5) z = _
    rw [pg_19_25]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_19_26 (z : ℝ) : Q z 19 26 = B557.pev [0] z := by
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
theorem Q_19_27 (z : ℝ) : Q z 19 27 = B557.pev [0] z := by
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
theorem Q_19_28 (z : ℝ) : Q z 19 28 = B557.pev [0] z := by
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
theorem Q_19_29 (z : ℝ) : Q z 19 29 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (19 : Fin 48).val ∈ idx 2 ∧ (29 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (19 : Fin 48).val = 4 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (29 : Fin 48).val = 6 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 4 6) z = _
    rw [pg_19_29]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_19_30 (z : ℝ) : Q z 19 30 = B557.pev [0] z := by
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
theorem Q_19_31 (z : ℝ) : Q z 19 31 = B557.pev [0] z := by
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
theorem Q_19_32 (z : ℝ) : Q z 19 32 = B557.pev [0] z := by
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
theorem Q_19_33 (z : ℝ) : Q z 19 33 = B557.pev [0] z := by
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
theorem Q_19_34 (z : ℝ) : Q z 19 34 = B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (19 : Fin 48).val ∈ idx 2 ∧ (34 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (19 : Fin 48).val = 4 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (34 : Fin 48).val = 7 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 4 7) z = _
    rw [pg_19_34]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_19_35 (z : ℝ) : Q z 19 35 = B557.pev [0] z := by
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
theorem Q_19_36 (z : ℝ) : Q z 19 36 = B557.pev [0] z := by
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
theorem Q_19_37 (z : ℝ) : Q z 19 37 = B557.pev [0] z := by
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
theorem Q_19_38 (z : ℝ) : Q z 19 38 = B557.pev [0] z := by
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
theorem Q_19_39 (z : ℝ) : Q z 19 39 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (19 : Fin 48).val ∈ idx 2 ∧ (39 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (19 : Fin 48).val = 4 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (39 : Fin 48).val = 8 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 4 8) z = _
    rw [pg_19_39]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_19_40 (z : ℝ) : Q z 19 40 = B557.pev [0] z := by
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
theorem Q_19_41 (z : ℝ) : Q z 19 41 = B557.pev [0] z := by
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
theorem Q_19_42 (z : ℝ) : Q z 19 42 = B557.pev [0] z := by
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
theorem Q_19_43 (z : ℝ) : Q z 19 43 = B557.pev [0] z := by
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
theorem Q_19_44 (z : ℝ) : Q z 19 44 = B557.pev [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (19 : Fin 48).val ∈ idx 2 ∧ (44 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (19 : Fin 48).val = 4 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (44 : Fin 48).val = 9 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 4 9) z = _
    rw [pg_19_44]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_19_45 (z : ℝ) : Q z 19 45 = B557.pev [0] z := by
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
theorem Q_19_46 (z : ℝ) : Q z 19 46 = B557.pev [0] z := by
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
theorem Q_19_47 (z : ℝ) : Q z 19 47 = B557.pev [0] z := by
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
theorem pg_42_0 : B557.pget B074.Q_n3g0 7 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_42_9 : B557.pget B074.Q_n3g0 7 1 = [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] := by decide +kernel
theorem pg_42_14 : B557.pget B074.Q_n3g0 7 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_42_16 : B557.pget B074.Q_n3g0 7 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_42_27 : B557.pget B074.Q_n3g0 7 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_42_37 : B557.pget B074.Q_n3g0 7 5 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by decide +kernel
theorem pg_42_41 : B557.pget B074.Q_n3g0 7 6 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by decide +kernel
theorem pg_42_42 : B557.pget B074.Q_n3g0 7 7 = [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] := by decide +kernel
theorem Q_42_0 (z : ℝ) : Q z 42 0 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (42 : Fin 48).val ∈ idx 0 ∧ (0 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (42 : Fin 48).val = 7 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (0 : Fin 48).val = 0 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 7 0) z = _
    rw [pg_42_0]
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
theorem Q_42_1 (z : ℝ) : Q z 42 1 = B557.pev [0] z := by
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
theorem Q_42_2 (z : ℝ) : Q z 42 2 = B557.pev [0] z := by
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
theorem Q_42_3 (z : ℝ) : Q z 42 3 = B557.pev [0] z := by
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
theorem Q_42_4 (z : ℝ) : Q z 42 4 = B557.pev [0] z := by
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
theorem Q_42_5 (z : ℝ) : Q z 42 5 = B557.pev [0] z := by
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
theorem Q_42_6 (z : ℝ) : Q z 42 6 = B557.pev [0] z := by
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
theorem Q_42_7 (z : ℝ) : Q z 42 7 = B557.pev [0] z := by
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
theorem Q_42_8 (z : ℝ) : Q z 42 8 = B557.pev [0] z := by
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
theorem Q_42_9 (z : ℝ) : Q z 42 9 = B557.pev [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (42 : Fin 48).val ∈ idx 0 ∧ (9 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (42 : Fin 48).val = 7 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (9 : Fin 48).val = 1 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 7 1) z = _
    rw [pg_42_9]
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
theorem Q_42_10 (z : ℝ) : Q z 42 10 = B557.pev [0] z := by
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
theorem Q_42_11 (z : ℝ) : Q z 42 11 = B557.pev [0] z := by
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
theorem Q_42_12 (z : ℝ) : Q z 42 12 = B557.pev [0] z := by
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
theorem Q_42_13 (z : ℝ) : Q z 42 13 = B557.pev [0] z := by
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
theorem Q_42_14 (z : ℝ) : Q z 42 14 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (42 : Fin 48).val ∈ idx 0 ∧ (14 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (42 : Fin 48).val = 7 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (14 : Fin 48).val = 2 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 7 2) z = _
    rw [pg_42_14]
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
theorem Q_42_15 (z : ℝ) : Q z 42 15 = B557.pev [0] z := by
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
theorem Q_42_16 (z : ℝ) : Q z 42 16 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (42 : Fin 48).val ∈ idx 0 ∧ (16 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (42 : Fin 48).val = 7 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (16 : Fin 48).val = 3 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 7 3) z = _
    rw [pg_42_16]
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
theorem Q_42_17 (z : ℝ) : Q z 42 17 = B557.pev [0] z := by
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
theorem Q_42_18 (z : ℝ) : Q z 42 18 = B557.pev [0] z := by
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
theorem Q_42_19 (z : ℝ) : Q z 42 19 = B557.pev [0] z := by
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
theorem Q_42_20 (z : ℝ) : Q z 42 20 = B557.pev [0] z := by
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
theorem Q_42_21 (z : ℝ) : Q z 42 21 = B557.pev [0] z := by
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
theorem Q_42_22 (z : ℝ) : Q z 42 22 = B557.pev [0] z := by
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
theorem Q_42_23 (z : ℝ) : Q z 42 23 = B557.pev [0] z := by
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
theorem Q_42_24 (z : ℝ) : Q z 42 24 = B557.pev [0] z := by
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
theorem Q_42_25 (z : ℝ) : Q z 42 25 = B557.pev [0] z := by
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
theorem Q_42_26 (z : ℝ) : Q z 42 26 = B557.pev [0] z := by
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
theorem Q_42_27 (z : ℝ) : Q z 42 27 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (42 : Fin 48).val ∈ idx 0 ∧ (27 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (42 : Fin 48).val = 7 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (27 : Fin 48).val = 4 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 7 4) z = _
    rw [pg_42_27]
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
theorem Q_42_28 (z : ℝ) : Q z 42 28 = B557.pev [0] z := by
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
theorem Q_42_29 (z : ℝ) : Q z 42 29 = B557.pev [0] z := by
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
theorem Q_42_30 (z : ℝ) : Q z 42 30 = B557.pev [0] z := by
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
theorem Q_42_31 (z : ℝ) : Q z 42 31 = B557.pev [0] z := by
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
theorem Q_42_32 (z : ℝ) : Q z 42 32 = B557.pev [0] z := by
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
theorem Q_42_33 (z : ℝ) : Q z 42 33 = B557.pev [0] z := by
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
theorem Q_42_34 (z : ℝ) : Q z 42 34 = B557.pev [0] z := by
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
theorem Q_42_35 (z : ℝ) : Q z 42 35 = B557.pev [0] z := by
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
theorem Q_42_36 (z : ℝ) : Q z 42 36 = B557.pev [0] z := by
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
theorem Q_42_37 (z : ℝ) : Q z 42 37 = B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (42 : Fin 48).val ∈ idx 0 ∧ (37 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (42 : Fin 48).val = 7 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (37 : Fin 48).val = 5 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 7 5) z = _
    rw [pg_42_37]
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
theorem Q_42_38 (z : ℝ) : Q z 42 38 = B557.pev [0] z := by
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
theorem Q_42_39 (z : ℝ) : Q z 42 39 = B557.pev [0] z := by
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
theorem Q_42_40 (z : ℝ) : Q z 42 40 = B557.pev [0] z := by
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
theorem Q_42_41 (z : ℝ) : Q z 42 41 = B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (42 : Fin 48).val ∈ idx 0 ∧ (41 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (42 : Fin 48).val = 7 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (41 : Fin 48).val = 6 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 7 6) z = _
    rw [pg_42_41]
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
theorem Q_42_42 (z : ℝ) : Q z 42 42 = B557.pev [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (42 : Fin 48).val ∈ idx 0 ∧ (42 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (42 : Fin 48).val = 7 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (42 : Fin 48).val = 7 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 7 7) z = _
    rw [pg_42_42]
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
theorem Q_42_43 (z : ℝ) : Q z 42 43 = B557.pev [0] z := by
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
theorem Q_42_44 (z : ℝ) : Q z 42 44 = B557.pev [0] z := by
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
theorem Q_42_45 (z : ℝ) : Q z 42 45 = B557.pev [0] z := by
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
theorem Q_42_46 (z : ℝ) : Q z 42 46 = B557.pev [0] z := by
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
theorem Q_42_47 (z : ℝ) : Q z 42 47 = B557.pev [0] z := by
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
theorem pg_43_1 : B557.pget B074.Q_n3g1 9 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_43_5 : B557.pget B074.Q_n3g1 9 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_43_10 : B557.pget B074.Q_n3g1 9 2 = [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] := by decide +kernel
theorem pg_43_15 : B557.pget B074.Q_n3g1 9 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_43_20 : B557.pget B074.Q_n3g1 9 4 = [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] := by decide +kernel
theorem pg_43_26 : B557.pget B074.Q_n3g1 9 5 = [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] := by decide +kernel
theorem pg_43_28 : B557.pget B074.Q_n3g1 9 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_43_35 : B557.pget B074.Q_n3g1 9 7 = [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] := by decide +kernel
theorem pg_43_36 : B557.pget B074.Q_n3g1 9 8 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by decide +kernel
theorem pg_43_43 : B557.pget B074.Q_n3g1 9 9 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by decide +kernel
theorem Q_43_0 (z : ℝ) : Q z 43 0 = B557.pev [0] z := by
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
theorem Q_43_1 (z : ℝ) : Q z 43 1 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (43 : Fin 48).val ∈ idx 1 ∧ (1 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (43 : Fin 48).val = 9 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (1 : Fin 48).val = 0 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 9 0) z = _
    rw [pg_43_1]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_43_2 (z : ℝ) : Q z 43 2 = B557.pev [0] z := by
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
theorem Q_43_3 (z : ℝ) : Q z 43 3 = B557.pev [0] z := by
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
theorem Q_43_4 (z : ℝ) : Q z 43 4 = B557.pev [0] z := by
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
theorem Q_43_5 (z : ℝ) : Q z 43 5 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (43 : Fin 48).val ∈ idx 1 ∧ (5 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (43 : Fin 48).val = 9 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (5 : Fin 48).val = 1 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 9 1) z = _
    rw [pg_43_5]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_43_6 (z : ℝ) : Q z 43 6 = B557.pev [0] z := by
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
theorem Q_43_7 (z : ℝ) : Q z 43 7 = B557.pev [0] z := by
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
theorem Q_43_8 (z : ℝ) : Q z 43 8 = B557.pev [0] z := by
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
theorem Q_43_9 (z : ℝ) : Q z 43 9 = B557.pev [0] z := by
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
theorem Q_43_10 (z : ℝ) : Q z 43 10 = B557.pev [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (43 : Fin 48).val ∈ idx 1 ∧ (10 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (43 : Fin 48).val = 9 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (10 : Fin 48).val = 2 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 9 2) z = _
    rw [pg_43_10]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_43_11 (z : ℝ) : Q z 43 11 = B557.pev [0] z := by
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
theorem Q_43_12 (z : ℝ) : Q z 43 12 = B557.pev [0] z := by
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
theorem Q_43_13 (z : ℝ) : Q z 43 13 = B557.pev [0] z := by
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
theorem Q_43_14 (z : ℝ) : Q z 43 14 = B557.pev [0] z := by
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
theorem Q_43_15 (z : ℝ) : Q z 43 15 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (43 : Fin 48).val ∈ idx 1 ∧ (15 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (43 : Fin 48).val = 9 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (15 : Fin 48).val = 3 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 9 3) z = _
    rw [pg_43_15]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_43_16 (z : ℝ) : Q z 43 16 = B557.pev [0] z := by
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
theorem Q_43_17 (z : ℝ) : Q z 43 17 = B557.pev [0] z := by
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
theorem Q_43_18 (z : ℝ) : Q z 43 18 = B557.pev [0] z := by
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
theorem Q_43_19 (z : ℝ) : Q z 43 19 = B557.pev [0] z := by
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
theorem Q_43_20 (z : ℝ) : Q z 43 20 = B557.pev [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (43 : Fin 48).val ∈ idx 1 ∧ (20 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (43 : Fin 48).val = 9 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (20 : Fin 48).val = 4 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 9 4) z = _
    rw [pg_43_20]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_43_21 (z : ℝ) : Q z 43 21 = B557.pev [0] z := by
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
theorem Q_43_22 (z : ℝ) : Q z 43 22 = B557.pev [0] z := by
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
theorem Q_43_23 (z : ℝ) : Q z 43 23 = B557.pev [0] z := by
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
theorem Q_43_24 (z : ℝ) : Q z 43 24 = B557.pev [0] z := by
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
theorem Q_43_25 (z : ℝ) : Q z 43 25 = B557.pev [0] z := by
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
theorem Q_43_26 (z : ℝ) : Q z 43 26 = B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (43 : Fin 48).val ∈ idx 1 ∧ (26 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (43 : Fin 48).val = 9 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (26 : Fin 48).val = 5 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 9 5) z = _
    rw [pg_43_26]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_43_27 (z : ℝ) : Q z 43 27 = B557.pev [0] z := by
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
theorem Q_43_28 (z : ℝ) : Q z 43 28 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (43 : Fin 48).val ∈ idx 1 ∧ (28 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (43 : Fin 48).val = 9 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (28 : Fin 48).val = 6 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 9 6) z = _
    rw [pg_43_28]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_43_29 (z : ℝ) : Q z 43 29 = B557.pev [0] z := by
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
theorem Q_43_30 (z : ℝ) : Q z 43 30 = B557.pev [0] z := by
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
theorem Q_43_31 (z : ℝ) : Q z 43 31 = B557.pev [0] z := by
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
theorem Q_43_32 (z : ℝ) : Q z 43 32 = B557.pev [0] z := by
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
theorem Q_43_33 (z : ℝ) : Q z 43 33 = B557.pev [0] z := by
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
theorem Q_43_34 (z : ℝ) : Q z 43 34 = B557.pev [0] z := by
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
theorem Q_43_35 (z : ℝ) : Q z 43 35 = B557.pev [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (43 : Fin 48).val ∈ idx 1 ∧ (35 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (43 : Fin 48).val = 9 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (35 : Fin 48).val = 7 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 9 7) z = _
    rw [pg_43_35]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_43_36 (z : ℝ) : Q z 43 36 = B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (43 : Fin 48).val ∈ idx 1 ∧ (36 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (43 : Fin 48).val = 9 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (36 : Fin 48).val = 8 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 9 8) z = _
    rw [pg_43_36]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_43_37 (z : ℝ) : Q z 43 37 = B557.pev [0] z := by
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
theorem Q_43_38 (z : ℝ) : Q z 43 38 = B557.pev [0] z := by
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
theorem Q_43_39 (z : ℝ) : Q z 43 39 = B557.pev [0] z := by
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
theorem Q_43_40 (z : ℝ) : Q z 43 40 = B557.pev [0] z := by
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
theorem Q_43_41 (z : ℝ) : Q z 43 41 = B557.pev [0] z := by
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
theorem Q_43_42 (z : ℝ) : Q z 43 42 = B557.pev [0] z := by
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
theorem Q_43_43 (z : ℝ) : Q z 43 43 = B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (43 : Fin 48).val ∈ idx 1 ∧ (43 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (43 : Fin 48).val = 9 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (43 : Fin 48).val = 9 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 9 9) z = _
    rw [pg_43_43]
  · intro bb hbb hne
    fin_cases bb
    · exact if_neg (by decide +kernel)
    · exact (hne rfl).elim
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
    · exact if_neg (by decide +kernel)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim
theorem Q_43_44 (z : ℝ) : Q z 43 44 = B557.pev [0] z := by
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
theorem Q_43_45 (z : ℝ) : Q z 43 45 = B557.pev [0] z := by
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
theorem Q_43_46 (z : ℝ) : Q z 43 46 = B557.pev [0] z := by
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
theorem Q_43_47 (z : ℝ) : Q z 43 47 = B557.pev [0] z := by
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
end CPhysLow074Mode3Rows18_19Clearing240
