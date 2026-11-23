import CPhysLow074Mode3Rows12_13PortAlgebra240
import Cert074
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows12_13Clearing240
noncomputable def idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]
noncomputable def tab : Fin 8 → B557.Raw3 := ![B074.Q_n3g0, B074.Q_n3g1, B074.Q_n3g2, B074.Q_n3g3, B074.Q_n3g4, B074.Q_n3g5, B074.Q_n3g6, B074.Q_n3g7]
noncomputable def Q (z : ℝ) : Matrix (Fin 48) (Fin 48) ℝ := fun i j =>
  ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
    B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z
  else 0
theorem pg_12_2 : B557.pget B074.Q_n3g2 3 0 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by decide +kernel
theorem pg_12_4 : B557.pget B074.Q_n3g2 3 1 = [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] := by decide +kernel
theorem pg_12_11 : B557.pget B074.Q_n3g2 3 2 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by decide +kernel
theorem pg_12_12 : B557.pget B074.Q_n3g2 3 3 = [81, 0, 1932, 0, 10468, 0, 1908, 0, -28778, 0, 1908, 0, 10468, 0, 1932, 0, 81] := by decide +kernel
theorem pg_12_19 : B557.pget B074.Q_n3g2 3 4 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by decide +kernel
theorem pg_12_25 : B557.pget B074.Q_n3g2 3 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_12_29 : B557.pget B074.Q_n3g2 3 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_12_34 : B557.pget B074.Q_n3g2 3 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_12_39 : B557.pget B074.Q_n3g2 3 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_12_44 : B557.pget B074.Q_n3g2 3 9 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem Q_12_0 (z : ℝ) : Q z 12 0 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_1 (z : ℝ) : Q z 12 1 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_2 (z : ℝ) : Q z 12 2 = B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (12 : Fin 48).val ∈ idx 2 ∧ (2 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (12 : Fin 48).val = 3 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (2 : Fin 48).val = 0 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 3 0) z = _
    rw [pg_12_2]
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
theorem Q_12_3 (z : ℝ) : Q z 12 3 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_4 (z : ℝ) : Q z 12 4 = B557.pev [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (12 : Fin 48).val ∈ idx 2 ∧ (4 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (12 : Fin 48).val = 3 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (4 : Fin 48).val = 1 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 3 1) z = _
    rw [pg_12_4]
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
theorem Q_12_5 (z : ℝ) : Q z 12 5 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_6 (z : ℝ) : Q z 12 6 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_7 (z : ℝ) : Q z 12 7 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_8 (z : ℝ) : Q z 12 8 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_9 (z : ℝ) : Q z 12 9 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_10 (z : ℝ) : Q z 12 10 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_11 (z : ℝ) : Q z 12 11 = B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (12 : Fin 48).val ∈ idx 2 ∧ (11 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (12 : Fin 48).val = 3 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (11 : Fin 48).val = 2 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 3 2) z = _
    rw [pg_12_11]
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
theorem Q_12_12 (z : ℝ) : Q z 12 12 = B557.pev [81, 0, 1932, 0, 10468, 0, 1908, 0, -28778, 0, 1908, 0, 10468, 0, 1932, 0, 81] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (12 : Fin 48).val ∈ idx 2 ∧ (12 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (12 : Fin 48).val = 3 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (12 : Fin 48).val = 3 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 3 3) z = _
    rw [pg_12_12]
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
theorem Q_12_13 (z : ℝ) : Q z 12 13 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_14 (z : ℝ) : Q z 12 14 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_15 (z : ℝ) : Q z 12 15 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_16 (z : ℝ) : Q z 12 16 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_17 (z : ℝ) : Q z 12 17 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_18 (z : ℝ) : Q z 12 18 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_19 (z : ℝ) : Q z 12 19 = B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (12 : Fin 48).val ∈ idx 2 ∧ (19 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (12 : Fin 48).val = 3 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (19 : Fin 48).val = 4 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 3 4) z = _
    rw [pg_12_19]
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
theorem Q_12_20 (z : ℝ) : Q z 12 20 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_21 (z : ℝ) : Q z 12 21 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_22 (z : ℝ) : Q z 12 22 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_23 (z : ℝ) : Q z 12 23 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_24 (z : ℝ) : Q z 12 24 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_25 (z : ℝ) : Q z 12 25 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (12 : Fin 48).val ∈ idx 2 ∧ (25 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (12 : Fin 48).val = 3 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (25 : Fin 48).val = 5 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 3 5) z = _
    rw [pg_12_25]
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
theorem Q_12_26 (z : ℝ) : Q z 12 26 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_27 (z : ℝ) : Q z 12 27 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_28 (z : ℝ) : Q z 12 28 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_29 (z : ℝ) : Q z 12 29 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (12 : Fin 48).val ∈ idx 2 ∧ (29 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (12 : Fin 48).val = 3 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (29 : Fin 48).val = 6 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 3 6) z = _
    rw [pg_12_29]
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
theorem Q_12_30 (z : ℝ) : Q z 12 30 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_31 (z : ℝ) : Q z 12 31 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_32 (z : ℝ) : Q z 12 32 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_33 (z : ℝ) : Q z 12 33 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_34 (z : ℝ) : Q z 12 34 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (12 : Fin 48).val ∈ idx 2 ∧ (34 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (12 : Fin 48).val = 3 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (34 : Fin 48).val = 7 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 3 7) z = _
    rw [pg_12_34]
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
theorem Q_12_35 (z : ℝ) : Q z 12 35 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_36 (z : ℝ) : Q z 12 36 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_37 (z : ℝ) : Q z 12 37 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_38 (z : ℝ) : Q z 12 38 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_39 (z : ℝ) : Q z 12 39 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (12 : Fin 48).val ∈ idx 2 ∧ (39 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (12 : Fin 48).val = 3 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (39 : Fin 48).val = 8 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 3 8) z = _
    rw [pg_12_39]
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
theorem Q_12_40 (z : ℝ) : Q z 12 40 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_41 (z : ℝ) : Q z 12 41 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_42 (z : ℝ) : Q z 12 42 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_43 (z : ℝ) : Q z 12 43 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_44 (z : ℝ) : Q z 12 44 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · have hm : (12 : Fin 48).val ∈ idx 2 ∧ (44 : Fin 48).val ∈ idx 2 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (2 : Fin 8)).idxOf (12 : Fin 48).val = 3 := rfl
    have hc : (idx (2 : Fin 8)).idxOf (44 : Fin 48).val = 9 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g2 3 9) z = _
    rw [pg_12_44]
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
theorem Q_12_45 (z : ℝ) : Q z 12 45 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_46 (z : ℝ) : Q z 12 46 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_12_47 (z : ℝ) : Q z 12 47 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem pg_13_3 : B557.pget B074.Q_n3g3 1 0 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by decide +kernel
theorem pg_13_13 : B557.pget B074.Q_n3g3 1 1 = [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] := by decide +kernel
theorem pg_13_17 : B557.pget B074.Q_n3g3 1 2 = [72, 0, -288, 0, 288, 0, 288, 0, -720, 0, 288, 0, 288, 0, -288, 0, 72] := by decide +kernel
theorem pg_13_18 : B557.pget B074.Q_n3g3 1 3 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by decide +kernel
theorem pg_13_24 : B557.pget B074.Q_n3g3 1 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_13_33 : B557.pget B074.Q_n3g3 1 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_13_38 : B557.pget B074.Q_n3g3 1 6 = [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] := by decide +kernel
theorem pg_13_40 : B557.pget B074.Q_n3g3 1 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem Q_13_0 (z : ℝ) : Q z 13 0 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_1 (z : ℝ) : Q z 13 1 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_2 (z : ℝ) : Q z 13 2 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_3 (z : ℝ) : Q z 13 3 = B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (13 : Fin 48).val ∈ idx 3 ∧ (3 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (13 : Fin 48).val = 1 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (3 : Fin 48).val = 0 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 1 0) z = _
    rw [pg_13_3]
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
theorem Q_13_4 (z : ℝ) : Q z 13 4 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_5 (z : ℝ) : Q z 13 5 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_6 (z : ℝ) : Q z 13 6 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_7 (z : ℝ) : Q z 13 7 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_8 (z : ℝ) : Q z 13 8 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_9 (z : ℝ) : Q z 13 9 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_10 (z : ℝ) : Q z 13 10 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_11 (z : ℝ) : Q z 13 11 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_12 (z : ℝ) : Q z 13 12 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_13 (z : ℝ) : Q z 13 13 = B557.pev [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (13 : Fin 48).val ∈ idx 3 ∧ (13 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (13 : Fin 48).val = 1 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (13 : Fin 48).val = 1 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 1 1) z = _
    rw [pg_13_13]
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
theorem Q_13_14 (z : ℝ) : Q z 13 14 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_15 (z : ℝ) : Q z 13 15 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_16 (z : ℝ) : Q z 13 16 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_17 (z : ℝ) : Q z 13 17 = B557.pev [72, 0, -288, 0, 288, 0, 288, 0, -720, 0, 288, 0, 288, 0, -288, 0, 72] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (13 : Fin 48).val ∈ idx 3 ∧ (17 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (13 : Fin 48).val = 1 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (17 : Fin 48).val = 2 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 1 2) z = _
    rw [pg_13_17]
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
theorem Q_13_18 (z : ℝ) : Q z 13 18 = B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (13 : Fin 48).val ∈ idx 3 ∧ (18 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (13 : Fin 48).val = 1 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (18 : Fin 48).val = 3 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 1 3) z = _
    rw [pg_13_18]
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
theorem Q_13_19 (z : ℝ) : Q z 13 19 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_20 (z : ℝ) : Q z 13 20 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_21 (z : ℝ) : Q z 13 21 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_22 (z : ℝ) : Q z 13 22 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_23 (z : ℝ) : Q z 13 23 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_24 (z : ℝ) : Q z 13 24 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (13 : Fin 48).val ∈ idx 3 ∧ (24 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (13 : Fin 48).val = 1 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (24 : Fin 48).val = 4 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 1 4) z = _
    rw [pg_13_24]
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
theorem Q_13_25 (z : ℝ) : Q z 13 25 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_26 (z : ℝ) : Q z 13 26 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_27 (z : ℝ) : Q z 13 27 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_28 (z : ℝ) : Q z 13 28 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_29 (z : ℝ) : Q z 13 29 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_30 (z : ℝ) : Q z 13 30 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_31 (z : ℝ) : Q z 13 31 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_32 (z : ℝ) : Q z 13 32 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_33 (z : ℝ) : Q z 13 33 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (13 : Fin 48).val ∈ idx 3 ∧ (33 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (13 : Fin 48).val = 1 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (33 : Fin 48).val = 5 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 1 5) z = _
    rw [pg_13_33]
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
theorem Q_13_34 (z : ℝ) : Q z 13 34 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_35 (z : ℝ) : Q z 13 35 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_36 (z : ℝ) : Q z 13 36 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_37 (z : ℝ) : Q z 13 37 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_38 (z : ℝ) : Q z 13 38 = B557.pev [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (13 : Fin 48).val ∈ idx 3 ∧ (38 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (13 : Fin 48).val = 1 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (38 : Fin 48).val = 6 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 1 6) z = _
    rw [pg_13_38]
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
theorem Q_13_39 (z : ℝ) : Q z 13 39 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_40 (z : ℝ) : Q z 13 40 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · have hm : (13 : Fin 48).val ∈ idx 3 ∧ (40 : Fin 48).val ∈ idx 3 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (3 : Fin 8)).idxOf (13 : Fin 48).val = 1 := rfl
    have hc : (idx (3 : Fin 8)).idxOf (40 : Fin 48).val = 7 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g3 1 7) z = _
    rw [pg_13_40]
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
theorem Q_13_41 (z : ℝ) : Q z 13 41 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_42 (z : ℝ) : Q z 13 42 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_43 (z : ℝ) : Q z 13 43 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_44 (z : ℝ) : Q z 13 44 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_45 (z : ℝ) : Q z 13 45 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_46 (z : ℝ) : Q z 13 46 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_13_47 (z : ℝ) : Q z 13 47 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem pg_36_1 : B557.pget B074.Q_n3g1 8 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_36_5 : B557.pget B074.Q_n3g1 8 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_36_10 : B557.pget B074.Q_n3g1 8 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_36_15 : B557.pget B074.Q_n3g1 8 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_36_20 : B557.pget B074.Q_n3g1 8 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_36_26 : B557.pget B074.Q_n3g1 8 5 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by decide +kernel
theorem pg_36_28 : B557.pget B074.Q_n3g1 8 6 = [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] := by decide +kernel
theorem pg_36_35 : B557.pget B074.Q_n3g1 8 7 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by decide +kernel
theorem pg_36_36 : B557.pget B074.Q_n3g1 8 8 = [81, 0, 1932, 0, 10468, 0, 1908, 0, -28778, 0, 1908, 0, 10468, 0, 1932, 0, 81] := by decide +kernel
theorem pg_36_43 : B557.pget B074.Q_n3g1 8 9 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by decide +kernel
theorem Q_36_0 (z : ℝ) : Q z 36 0 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_1 (z : ℝ) : Q z 36 1 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (36 : Fin 48).val ∈ idx 1 ∧ (1 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (36 : Fin 48).val = 8 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (1 : Fin 48).val = 0 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 8 0) z = _
    rw [pg_36_1]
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
theorem Q_36_2 (z : ℝ) : Q z 36 2 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_3 (z : ℝ) : Q z 36 3 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_4 (z : ℝ) : Q z 36 4 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_5 (z : ℝ) : Q z 36 5 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (36 : Fin 48).val ∈ idx 1 ∧ (5 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (36 : Fin 48).val = 8 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (5 : Fin 48).val = 1 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 8 1) z = _
    rw [pg_36_5]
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
theorem Q_36_6 (z : ℝ) : Q z 36 6 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_7 (z : ℝ) : Q z 36 7 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_8 (z : ℝ) : Q z 36 8 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_9 (z : ℝ) : Q z 36 9 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_10 (z : ℝ) : Q z 36 10 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (36 : Fin 48).val ∈ idx 1 ∧ (10 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (36 : Fin 48).val = 8 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (10 : Fin 48).val = 2 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 8 2) z = _
    rw [pg_36_10]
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
theorem Q_36_11 (z : ℝ) : Q z 36 11 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_12 (z : ℝ) : Q z 36 12 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_13 (z : ℝ) : Q z 36 13 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_14 (z : ℝ) : Q z 36 14 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_15 (z : ℝ) : Q z 36 15 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (36 : Fin 48).val ∈ idx 1 ∧ (15 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (36 : Fin 48).val = 8 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (15 : Fin 48).val = 3 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 8 3) z = _
    rw [pg_36_15]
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
theorem Q_36_16 (z : ℝ) : Q z 36 16 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_17 (z : ℝ) : Q z 36 17 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_18 (z : ℝ) : Q z 36 18 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_19 (z : ℝ) : Q z 36 19 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_20 (z : ℝ) : Q z 36 20 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (36 : Fin 48).val ∈ idx 1 ∧ (20 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (36 : Fin 48).val = 8 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (20 : Fin 48).val = 4 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 8 4) z = _
    rw [pg_36_20]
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
theorem Q_36_21 (z : ℝ) : Q z 36 21 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_22 (z : ℝ) : Q z 36 22 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_23 (z : ℝ) : Q z 36 23 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_24 (z : ℝ) : Q z 36 24 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_25 (z : ℝ) : Q z 36 25 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_26 (z : ℝ) : Q z 36 26 = B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (36 : Fin 48).val ∈ idx 1 ∧ (26 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (36 : Fin 48).val = 8 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (26 : Fin 48).val = 5 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 8 5) z = _
    rw [pg_36_26]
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
theorem Q_36_27 (z : ℝ) : Q z 36 27 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_28 (z : ℝ) : Q z 36 28 = B557.pev [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (36 : Fin 48).val ∈ idx 1 ∧ (28 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (36 : Fin 48).val = 8 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (28 : Fin 48).val = 6 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 8 6) z = _
    rw [pg_36_28]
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
theorem Q_36_29 (z : ℝ) : Q z 36 29 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_30 (z : ℝ) : Q z 36 30 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_31 (z : ℝ) : Q z 36 31 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_32 (z : ℝ) : Q z 36 32 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_33 (z : ℝ) : Q z 36 33 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_34 (z : ℝ) : Q z 36 34 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_35 (z : ℝ) : Q z 36 35 = B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (36 : Fin 48).val ∈ idx 1 ∧ (35 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (36 : Fin 48).val = 8 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (35 : Fin 48).val = 7 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 8 7) z = _
    rw [pg_36_35]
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
theorem Q_36_36 (z : ℝ) : Q z 36 36 = B557.pev [81, 0, 1932, 0, 10468, 0, 1908, 0, -28778, 0, 1908, 0, 10468, 0, 1932, 0, 81] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (36 : Fin 48).val ∈ idx 1 ∧ (36 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (36 : Fin 48).val = 8 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (36 : Fin 48).val = 8 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 8 8) z = _
    rw [pg_36_36]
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
theorem Q_36_37 (z : ℝ) : Q z 36 37 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_38 (z : ℝ) : Q z 36 38 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_39 (z : ℝ) : Q z 36 39 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_40 (z : ℝ) : Q z 36 40 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_41 (z : ℝ) : Q z 36 41 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_42 (z : ℝ) : Q z 36 42 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_43 (z : ℝ) : Q z 36 43 = B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · have hm : (36 : Fin 48).val ∈ idx 1 ∧ (43 : Fin 48).val ∈ idx 1 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (1 : Fin 8)).idxOf (36 : Fin 48).val = 8 := rfl
    have hc : (idx (1 : Fin 8)).idxOf (43 : Fin 48).val = 9 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g1 8 9) z = _
    rw [pg_36_43]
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
theorem Q_36_44 (z : ℝ) : Q z 36 44 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_45 (z : ℝ) : Q z 36 45 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_46 (z : ℝ) : Q z 36 46 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_36_47 (z : ℝ) : Q z 36 47 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem pg_37_0 : B557.pget B074.Q_n3g0 5 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_37_9 : B557.pget B074.Q_n3g0 5 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_37_14 : B557.pget B074.Q_n3g0 5 2 = [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] := by decide +kernel
theorem pg_37_16 : B557.pget B074.Q_n3g0 5 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
theorem pg_37_27 : B557.pget B074.Q_n3g0 5 4 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by decide +kernel
theorem pg_37_37 : B557.pget B074.Q_n3g0 5 5 = [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] := by decide +kernel
theorem pg_37_41 : B557.pget B074.Q_n3g0 5 6 = [72, 0, -288, 0, 288, 0, 288, 0, -720, 0, 288, 0, 288, 0, -288, 0, 72] := by decide +kernel
theorem pg_37_42 : B557.pget B074.Q_n3g0 5 7 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by decide +kernel
theorem Q_37_0 (z : ℝ) : Q z 37 0 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (37 : Fin 48).val ∈ idx 0 ∧ (0 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (37 : Fin 48).val = 5 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (0 : Fin 48).val = 0 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 5 0) z = _
    rw [pg_37_0]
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
theorem Q_37_1 (z : ℝ) : Q z 37 1 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_2 (z : ℝ) : Q z 37 2 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_3 (z : ℝ) : Q z 37 3 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_4 (z : ℝ) : Q z 37 4 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_5 (z : ℝ) : Q z 37 5 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_6 (z : ℝ) : Q z 37 6 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_7 (z : ℝ) : Q z 37 7 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_8 (z : ℝ) : Q z 37 8 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_9 (z : ℝ) : Q z 37 9 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (37 : Fin 48).val ∈ idx 0 ∧ (9 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (37 : Fin 48).val = 5 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (9 : Fin 48).val = 1 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 5 1) z = _
    rw [pg_37_9]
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
theorem Q_37_10 (z : ℝ) : Q z 37 10 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_11 (z : ℝ) : Q z 37 11 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_12 (z : ℝ) : Q z 37 12 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_13 (z : ℝ) : Q z 37 13 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_14 (z : ℝ) : Q z 37 14 = B557.pev [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (37 : Fin 48).val ∈ idx 0 ∧ (14 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (37 : Fin 48).val = 5 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (14 : Fin 48).val = 2 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 5 2) z = _
    rw [pg_37_14]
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
theorem Q_37_15 (z : ℝ) : Q z 37 15 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_16 (z : ℝ) : Q z 37 16 = B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (37 : Fin 48).val ∈ idx 0 ∧ (16 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (37 : Fin 48).val = 5 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (16 : Fin 48).val = 3 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 5 3) z = _
    rw [pg_37_16]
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
theorem Q_37_17 (z : ℝ) : Q z 37 17 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_18 (z : ℝ) : Q z 37 18 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_19 (z : ℝ) : Q z 37 19 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_20 (z : ℝ) : Q z 37 20 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_21 (z : ℝ) : Q z 37 21 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_22 (z : ℝ) : Q z 37 22 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_23 (z : ℝ) : Q z 37 23 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_24 (z : ℝ) : Q z 37 24 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_25 (z : ℝ) : Q z 37 25 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_26 (z : ℝ) : Q z 37 26 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_27 (z : ℝ) : Q z 37 27 = B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (37 : Fin 48).val ∈ idx 0 ∧ (27 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (37 : Fin 48).val = 5 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (27 : Fin 48).val = 4 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 5 4) z = _
    rw [pg_37_27]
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
theorem Q_37_28 (z : ℝ) : Q z 37 28 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_29 (z : ℝ) : Q z 37 29 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_30 (z : ℝ) : Q z 37 30 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_31 (z : ℝ) : Q z 37 31 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_32 (z : ℝ) : Q z 37 32 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_33 (z : ℝ) : Q z 37 33 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_34 (z : ℝ) : Q z 37 34 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_35 (z : ℝ) : Q z 37 35 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_36 (z : ℝ) : Q z 37 36 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_37 (z : ℝ) : Q z 37 37 = B557.pev [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (37 : Fin 48).val ∈ idx 0 ∧ (37 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (37 : Fin 48).val = 5 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (37 : Fin 48).val = 5 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 5 5) z = _
    rw [pg_37_37]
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
theorem Q_37_38 (z : ℝ) : Q z 37 38 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_39 (z : ℝ) : Q z 37 39 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_40 (z : ℝ) : Q z 37 40 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_41 (z : ℝ) : Q z 37 41 = B557.pev [72, 0, -288, 0, 288, 0, 288, 0, -720, 0, 288, 0, 288, 0, -288, 0, 72] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (37 : Fin 48).val ∈ idx 0 ∧ (41 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (37 : Fin 48).val = 5 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (41 : Fin 48).val = 6 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 5 6) z = _
    rw [pg_37_41]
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
theorem Q_37_42 (z : ℝ) : Q z 37 42 = B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z := by
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · have hm : (37 : Fin 48).val ∈ idx 0 ∧ (42 : Fin 48).val ∈ idx 0 := by decide +kernel
    rw [if_pos hm]
    have hr : (idx (0 : Fin 8)).idxOf (37 : Fin 48).val = 5 := rfl
    have hc : (idx (0 : Fin 8)).idxOf (42 : Fin 48).val = 7 := rfl
    simp only [hr, hc]
    change B557.pev (B557.pget B074.Q_n3g0 5 7) z = _
    rw [pg_37_42]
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
theorem Q_37_43 (z : ℝ) : Q z 37 43 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_44 (z : ℝ) : Q z 37 44 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_45 (z : ℝ) : Q z 37 45 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_46 (z : ℝ) : Q z 37 46 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
theorem Q_37_47 (z : ℝ) : Q z 37 47 = B557.pev [0] z := by
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_zero, mul_zero, add_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro bb hbb
  fin_cases bb
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
  · exact if_neg (by decide +kernel)
end CPhysLow074Mode3Rows12_13Clearing240
