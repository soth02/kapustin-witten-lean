import Dense04Embed
import Mathlib.Tactic.Module

set_option autoImplicit false

open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal

namespace CPhysUnit557DenseRows04Polynomial275

noncomputable section

noncomputable def j_lit : Mat8 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0]]

noncomputable def j2_lit : Mat8 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, -1]]

noncomputable def adT2_lit : Mat3 :=
  ![![0, 0, 0], ![0, -1, 0], ![0, 0, -1]]

theorem j_eq_lit : j = j_lit := CPhysUnitLambda145.j_table
theorem j2_eq_lit : j * j = j2_lit := CPhysUnitLambda145.j_square

theorem adT_square : adT * adT = adT2_lit := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [adT2_lit, Matrix.mul_apply, Fin.sum_univ_succ, adT]

theorem j_mul_j_mul_j : (j * j) * j = -j := by
  rw [show (j * j) * j = j ^ 3 by noncomm_ring, CPhysUnitLambda145.j_cube]

theorem adT_mul_adT_mul_adT : (adT * adT) * adT = -adT := by
  rw [show (adT * adT) * adT = adT ^ 3 by noncomm_ring, CPhysUnitLambda145.adT_cube]

theorem L_mul_L : L * L = kr 1 adT2_lit := by
  unfold L
  rw [KWCPhysFrame007.kr_mul, Matrix.mul_one, adT_square]

theorem G_mul_L : G * L = kr j_lit adT + kr 1 adT2_lit := by
  unfold G
  rw [add_mul, L_mul_L, ← j_eq_lit]
  congr 1
  unfold L
  rw [KWCPhysFrame007.kr_mul, Matrix.mul_one, Matrix.one_mul]

theorem G_mul_G : G * G = kr j2_lit 1 + (2 : ℝ) • kr j_lit adT + kr 1 adT2_lit := by
  rw [← j_eq_lit, ← j2_eq_lit, ← adT_square]
  have h1 : kr j (1 : Mat3) * kr j (1 : Mat3) = kr (j * j) 1 := by
    rw [KWCPhysFrame007.kr_mul, Matrix.mul_one]
  have h2 : kr j (1 : Mat3) * kr (1 : Mat8) adT = kr j adT := by
    rw [KWCPhysFrame007.kr_mul, Matrix.mul_one, Matrix.one_mul]
  have h3 : kr (1 : Mat8) adT * kr j (1 : Mat3) = kr j adT := by
    rw [KWCPhysFrame007.kr_mul, Matrix.one_mul, Matrix.mul_one]
  have h4 : kr (1 : Mat8) adT * kr (1 : Mat8) adT = kr 1 (adT * adT) := by
    rw [KWCPhysFrame007.kr_mul, Matrix.mul_one]
  change (kr j 1 + kr 1 adT) * (kr j 1 + kr 1 adT) = _
  rw [add_mul, mul_add, mul_add, h1, h2, h3, h4, two_smul]
  abel

theorem G_cube_kr : (G * G) * G =
    -kr j 1 - kr 1 adT + (3 : ℝ) • kr (j * j) adT + (3 : ℝ) • kr j (adT * adT) := by
  have h1 : kr (j * j) (1 : Mat3) * kr j (1 : Mat3) = -kr j 1 := by
    rw [KWCPhysFrame007.kr_mul, Matrix.mul_one, j_mul_j_mul_j, KWCPhysFrame007.kr_neg_left]
  have h2 : kr (j * j) (1 : Mat3) * kr (1 : Mat8) adT = kr (j * j) adT := by
    rw [KWCPhysFrame007.kr_mul, Matrix.mul_one, Matrix.one_mul]
  have h3 : kr j adT * kr j (1 : Mat3) = kr (j * j) adT := by
    rw [KWCPhysFrame007.kr_mul, Matrix.mul_one]
  have h4 : kr j adT * kr (1 : Mat8) adT = kr j (adT * adT) := by
    rw [KWCPhysFrame007.kr_mul, Matrix.mul_one]
  have h5 : kr (1 : Mat8) (adT * adT) * kr j (1 : Mat3) = kr j (adT * adT) := by
    rw [KWCPhysFrame007.kr_mul, Matrix.one_mul, Matrix.mul_one]
  have h6 : kr (1 : Mat8) (adT * adT) * kr (1 : Mat8) adT = -kr 1 adT := by
    rw [KWCPhysFrame007.kr_mul, Matrix.mul_one, adT_mul_adT_mul_adT, KWCPhysFrame007.kr_neg_right]
  rw [G_mul_G, ← j_eq_lit, ← j2_eq_lit, ← adT_square]
  change (kr (j * j) 1 + (2 : ℝ) • kr j adT + kr 1 (adT * adT)) * (kr j 1 + kr 1 adT) = _
  simp only [add_mul, mul_add, Matrix.smul_mul, h1, h2, h3, h4, h5, h6]
  module

theorem G_fourth_kr : (G * G) * (G * G) =
    -kr (j * j) 1 - kr 1 (adT * adT) - (8 : ℝ) • kr j adT + (6 : ℝ) • kr (j * j) (adT * adT) := by
  have h1 : kr j (1 : Mat3) * kr j (1 : Mat3) = kr (j * j) 1 := by
    rw [KWCPhysFrame007.kr_mul, Matrix.mul_one]
  have h2 : kr j (1 : Mat3) * kr (1 : Mat8) adT = kr j adT := by
    rw [KWCPhysFrame007.kr_mul, Matrix.mul_one, Matrix.one_mul]
  have h3 : kr (1 : Mat8) adT * kr j (1 : Mat3) = kr j adT := by
    rw [KWCPhysFrame007.kr_mul, Matrix.one_mul, Matrix.mul_one]
  have h4 : kr (1 : Mat8) adT * kr (1 : Mat8) adT = kr 1 (adT * adT) := by
    rw [KWCPhysFrame007.kr_mul, Matrix.mul_one]
  have h5 : kr (j * j) adT * kr j (1 : Mat3) = -kr j adT := by
    rw [KWCPhysFrame007.kr_mul, Matrix.mul_one, j_mul_j_mul_j, KWCPhysFrame007.kr_neg_left]
  have h6 : kr (j * j) adT * kr (1 : Mat8) adT = kr (j * j) (adT * adT) := by
    rw [KWCPhysFrame007.kr_mul, Matrix.mul_one]
  have h7 : kr j (adT * adT) * kr j (1 : Mat3) = kr (j * j) (adT * adT) := by
    rw [KWCPhysFrame007.kr_mul, Matrix.mul_one]
  have h8 : kr j (adT * adT) * kr (1 : Mat8) adT = -kr j adT := by
    rw [KWCPhysFrame007.kr_mul, Matrix.mul_one, adT_mul_adT_mul_adT, KWCPhysFrame007.kr_neg_right]
  rw [← mul_assoc, G_cube_kr]
  change (-kr j 1 - kr 1 adT + (3 : ℝ) • kr (j * j) adT + (3 : ℝ) • kr j (adT * adT)) *
    (kr j 1 + kr 1 adT) = _
  simp only [add_mul, sub_mul, neg_mul, mul_add, Matrix.smul_mul, h1, h2, h3, h4, h5, h6, h7, h8]
  module

theorem lambda_rr_kr (r c : Fin 24) :
    Λ (Fin.castAdd 24 r) (Fin.castAdd 24 c) =
      (if r = c then 1 else 0) + (1 / 2 : ℝ) * (kr j2_lit adT2_lit r c - kr j_lit adT r c) := by
  unfold Λ
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr, G_fourth_kr, G_mul_G,
    ← j_eq_lit, ← j2_eq_lit, ← adT_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem lambda_ri_kr (r c : Fin 24) :
    Λ (Fin.castAdd 24 r) (Fin.natAdd 24 c) =
      kr j_lit 1 r c + kr 1 adT r c +
        (1 / 2 : ℝ) * (kr j2_lit adT r c + kr j_lit adT2_lit r c) := by
  unfold Λ
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri, G_cube_kr,
    ← j_eq_lit, ← j2_eq_lit, ← adT_square]
  change (7 / 6 : ℝ) * (kr j 1 + kr 1 adT) r c + _ = _
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem lambda_ir_kr (r c : Fin 24) :
    Λ (Fin.natAdd 24 r) (Fin.castAdd 24 c) =
      -(kr j_lit 1 r c + kr 1 adT r c +
        (1 / 2 : ℝ) * (kr j2_lit adT r c + kr j_lit adT2_lit r c)) := by
  unfold Λ
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir, G_cube_kr,
    ← j_eq_lit, ← j2_eq_lit, ← adT_square]
  change -((7 / 6 : ℝ) * (kr j 1 + kr 1 adT) r c + _) = _
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem lambda_ii_kr (r c : Fin 24) :
    Λ (Fin.natAdd 24 r) (Fin.natAdd 24 c) =
      (if r = c then 1 else 0) + (1 / 2 : ℝ) * (kr j2_lit adT2_lit r c - kr j_lit adT r c) := by
  unfold Λ
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii, G_fourth_kr, G_mul_G,
    ← j_eq_lit, ← j2_eq_lit, ← adT_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem mode_sq_rr_kr (r c : Fin 24) :
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 r) (Fin.castAdd 24 c) =
      (if r = c then 1 else 0) - (kr j2_lit 1 r c + 2 * kr j_lit adT r c + kr 1 adT2_lit r c) := by
  rw [CPhysUnit557ModeBlockCompression275.mode_square_rr, G_mul_G]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

theorem mode_sq_ri_kr (r c : Fin 24) :
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 r) (Fin.natAdd 24 c) =
      2 * (kr j_lit 1 r c + kr 1 adT r c) := by
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ri, ← j_eq_lit]
  rfl

theorem mode_sq_ir_kr (r c : Fin 24) :
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 r) (Fin.castAdd 24 c) =
      -(2 * (kr j_lit 1 r c + kr 1 adT r c)) := by
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ir, ← j_eq_lit]
  rfl

theorem mode_sq_ii_kr (r c : Fin 24) :
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 r) (Fin.natAdd 24 c) =
      (if r = c then 1 else 0) - (kr j2_lit 1 r c + 2 * kr j_lit adT r c + kr 1 adT2_lit r c) := by
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ii, G_mul_G]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

theorem j_row1 (q : Fin 8) : j_lit 1 q = 0 := by
  fin_cases q <;> rfl

theorem j2_row1 (q : Fin 8) : j2_lit 1 q = 0 := by
  fin_cases q <;> rfl

theorem one8_row1 (q : Fin 8) : (1 : Mat8) 1 q = if q.val = 1 then 1 else 0 := by
  fin_cases q <;> rfl

theorem adT_row1 (f : Fin 3) : adT 1 f = if f.val = 2 then -1 else 0 := by
  fin_cases f <;> rfl

theorem adT2_row1 (f : Fin 3) : adT2_lit 1 f = if f.val = 1 then -1 else 0 := by
  fin_cases f <;> rfl

theorem kr_j_row4 (D : Mat3) (c : Fin 24) : kr j_lit D 4 c = 0 := by
  unfold kr
  change j_lit 1 (slot c) * D 1 (fibre c) = 0
  rw [j_row1, zero_mul]

theorem kr_j2_row4 (D : Mat3) (c : Fin 24) : kr j2_lit D 4 c = 0 := by
  unfold kr
  change j2_lit 1 (slot c) * D 1 (fibre c) = 0
  rw [j2_row1, zero_mul]

theorem L_row4 (c : Fin 24) : kr 1 adT 4 c = if c = 5 then -1 else 0 := by
  unfold kr
  change (1 : Mat8) 1 (slot c) * adT 1 (fibre c) = if c = 5 then -1 else 0
  rw [one8_row1, adT_row1]
  have hdiv : (slot c).val = 1 ∧ (fibre c).val = 2 ↔ c.val = (5 : Fin 24).val := by
    change c.val / 3 = 1 ∧ c.val % 3 = 2 ↔ c.val = 5
    omega
  by_cases h5 : c = 5
  · subst h5
    have hs : (slot 5).val = 1 := rfl
    have hf : (fibre 5).val = 2 := rfl
    rw [if_pos hs, if_pos hf, if_pos rfl, one_mul]
  · rw [if_neg h5]
    by_cases hs : (slot c).val = 1
    · by_cases hf : (fibre c).val = 2
      · exfalso; exact h5 (Fin.ext (hdiv.mp ⟨hs, hf⟩))
      · rw [if_pos hs, if_neg hf, mul_zero]
    · rw [if_neg hs, zero_mul]

theorem L2_row4 (c : Fin 24) : kr 1 adT2_lit 4 c = if c = 4 then -1 else 0 := by
  unfold kr
  change (1 : Mat8) 1 (slot c) * adT2_lit 1 (fibre c) = if c = 4 then -1 else 0
  rw [one8_row1, adT2_row1]
  have hdiv : (slot c).val = 1 ∧ (fibre c).val = 1 ↔ c.val = (4 : Fin 24).val := by
    change c.val / 3 = 1 ∧ c.val % 3 = 1 ↔ c.val = 4
    omega
  by_cases h4 : c = 4
  · subst h4
    have hs : (slot 4).val = 1 := rfl
    have hf : (fibre 4).val = 1 := rfl
    rw [if_pos hs, if_pos hf, if_pos rfl, one_mul]
  · rw [if_neg h4]
    by_cases hs : (slot c).val = 1
    · by_cases hf : (fibre c).val = 1
      · exfalso; exact h4 (Fin.ext (hdiv.mp ⟨hs, hf⟩))
      · rw [if_pos hs, if_neg hf, mul_zero]
    · rw [if_neg hs, zero_mul]

theorem lambda_rr_row4 (c : Fin 24) :
    Λ (Fin.castAdd 24 4) (Fin.castAdd 24 c) = if (4 : Fin 24) = c then 1 else 0 := by
  rw [lambda_rr_kr, kr_j2_row4, kr_j_row4]
  ring

theorem lambda_ri_row4 (c : Fin 24) :
    Λ (Fin.castAdd 24 4) (Fin.natAdd 24 c) = if c = 5 then -1 else 0 := by
  rw [lambda_ri_kr, kr_j_row4, kr_j2_row4, kr_j_row4, L_row4]
  ring

theorem lambda_ir_row4 (c : Fin 24) :
    Λ (Fin.natAdd 24 4) (Fin.castAdd 24 c) = if c = 5 then 1 else 0 := by
  rw [lambda_ir_kr, kr_j_row4, kr_j2_row4, kr_j_row4, L_row4]
  split_ifs <;> ring

theorem lambda_ii_row4 (c : Fin 24) :
    Λ (Fin.natAdd 24 4) (Fin.natAdd 24 c) = if (4 : Fin 24) = c then 1 else 0 := by
  rw [lambda_ii_kr, kr_j2_row4, kr_j_row4]
  ring

theorem mode_sq_rr_row4 (c : Fin 24) :
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 4) (Fin.castAdd 24 c) =
      (if (4 : Fin 24) = c then 1 else 0) - (if c = 4 then -1 else 0) := by
  rw [mode_sq_rr_kr, kr_j2_row4, kr_j_row4, L2_row4]
  ring

theorem mode_sq_ri_row4 (c : Fin 24) :
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.castAdd 24 4) (Fin.natAdd 24 c) =
      2 * (if c = 5 then -1 else 0) := by
  rw [mode_sq_ri_kr, kr_j_row4, L_row4]
  ring

theorem mode_sq_ir_row4 (c : Fin 24) :
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 4) (Fin.castAdd 24 c) =
      -(2 * (if c = 5 then -1 else 0)) := by
  rw [mode_sq_ir_kr, kr_j_row4, L_row4]
  ring

theorem mode_sq_ii_row4 (c : Fin 24) :
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 4) (Fin.natAdd 24 c) =
      (if (4 : Fin 24) = c then 1 else 0) - (if c = 4 then -1 else 0) := by
  rw [mode_sq_ii_kr, kr_j2_row4, kr_j_row4, L2_row4]
  ring

theorem Lambda_mul_row4 (M : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) (q : Fin (24 + 24)) :
    (Λ * M) 4 q = M 4 q - M 29 q := by
  change (Λ * M) (Fin.castAdd 24 4) q = M (Fin.castAdd 24 4) q - M (Fin.natAdd 24 5) q
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp only [lambda_rr_row4, lambda_ri_row4, ite_mul, one_mul, neg_one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem Lambda_mul_row28 (M : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) (q : Fin (24 + 24)) :
    (Λ * M) 28 q = M 5 q + M 28 q := by
  change (Λ * M) (Fin.natAdd 24 4) q = M (Fin.castAdd 24 5) q + M (Fin.natAdd 24 4) q
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp only [lambda_ir_row4, lambda_ii_row4, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]


theorem Lam_2_2 : Λ 2 2 = (1 : ℝ) := by
  change Λ (Fin.castAdd 24 2) (Fin.castAdd 24 2) = (1 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (2 : Fin 24) = 2 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 2) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 2) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 2) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_2_4 : Λ 2 4 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 2) (Fin.castAdd 24 4) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (2 : Fin 24) = 4 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 4) = (0 : ℝ) := rfl
  have hj : j_lit (slot 2) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 4) = (1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_2_11 : Λ 2 11 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 2) (Fin.castAdd 24 11) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (2 : Fin 24) = 11 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 11) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 11) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 2) (slot 11) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 11) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_2_12 : Λ 2 12 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 2) (Fin.castAdd 24 12) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (2 : Fin 24) = 12 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 12) = (0 : ℝ) := rfl
  have hj : j_lit (slot 2) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 12) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_2_19 : Λ 2 19 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 2) (Fin.castAdd 24 19) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (2 : Fin 24) = 19 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 19) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 19) = (0 : ℝ) := rfl
  have hj : j_lit (slot 2) (slot 19) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 19) = (1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_2_25 : Λ 2 25 = (1 : ℝ) := by
  change Λ (Fin.castAdd 24 2) (Fin.natAdd 24 1) = (1 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 2) (slot 1) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 2) (fibre 1) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 2) (slot 1) = (1 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 1) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 1) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_2_29 : Λ 2 29 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 2) (Fin.natAdd 24 5) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 2) (slot 5) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 2) (fibre 5) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 2) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 5) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 5) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_2_34 : Λ 2 34 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 2) (Fin.natAdd 24 10) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 2) (slot 10) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 2) (fibre 10) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 2) (slot 10) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 10) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 10) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 10) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_2_39 : Λ 2 39 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 2) (Fin.natAdd 24 15) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 2) (slot 15) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 2) (fibre 15) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 2) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 15) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 15) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_2_44 : Λ 2 44 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 2) (Fin.natAdd 24 20) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 2) (slot 20) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 2) (fibre 20) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 2) (slot 20) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 20) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 20) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 20) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_4_2 : Λ 4 2 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 4) (Fin.castAdd 24 2) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (4 : Fin 24) = 2 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 2) = (0 : ℝ) := rfl
  have hj : j_lit (slot 4) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 2) = (-1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_4_4 : Λ 4 4 = (1 : ℝ) := by
  change Λ (Fin.castAdd 24 4) (Fin.castAdd 24 4) = (1 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (4 : Fin 24) = 4 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 4) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 4) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 4) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_4_11 : Λ 4 11 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 4) (Fin.castAdd 24 11) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (4 : Fin 24) = 11 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 11) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 11) = (0 : ℝ) := rfl
  have hj : j_lit (slot 4) (slot 11) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 11) = (-1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_4_12 : Λ 4 12 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 4) (Fin.castAdd 24 12) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (4 : Fin 24) = 12 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 12) = (0 : ℝ) := rfl
  have hj : j_lit (slot 4) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 12) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_4_19 : Λ 4 19 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 4) (Fin.castAdd 24 19) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (4 : Fin 24) = 19 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 19) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 19) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 4) (slot 19) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 19) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_4_25 : Λ 4 25 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 4) (Fin.natAdd 24 1) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 4) (slot 1) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 4) (fibre 1) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 4) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 1) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 1) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_4_29 : Λ 4 29 = (-1 : ℝ) := by
  change Λ (Fin.castAdd 24 4) (Fin.natAdd 24 5) = (-1 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 4) (slot 5) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 4) (fibre 5) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 4) (slot 5) = (1 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 5) = (-1 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 5) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_4_34 : Λ 4 34 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 4) (Fin.natAdd 24 10) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 4) (slot 10) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 4) (fibre 10) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 4) (slot 10) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 10) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 10) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 10) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_4_39 : Λ 4 39 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 4) (Fin.natAdd 24 15) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 4) (slot 15) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 4) (fibre 15) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 4) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 15) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 15) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_4_44 : Λ 4 44 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 4) (Fin.natAdd 24 20) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 4) (slot 20) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 4) (fibre 20) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 4) (slot 20) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 20) = (-1 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 20) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 20) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_11_2 : Λ 11 2 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 11) (Fin.castAdd 24 2) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (11 : Fin 24) = 2 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 2) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 11) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 2) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_11_4 : Λ 11 4 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 11) (Fin.castAdd 24 4) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (11 : Fin 24) = 4 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 4) = (0 : ℝ) := rfl
  have hj : j_lit (slot 11) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 4) = (1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_11_11 : Λ 11 11 = (3 / 2 : ℝ) := by
  change Λ (Fin.castAdd 24 11) (Fin.castAdd 24 11) = (3 / 2 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (11 : Fin 24) = 11 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 11) = (-1 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 11) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 11) (slot 11) = (0 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 11) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_11_12 : Λ 11 12 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 11) (Fin.castAdd 24 12) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (11 : Fin 24) = 12 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 12) = (0 : ℝ) := rfl
  have hj : j_lit (slot 11) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 12) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_11_19 : Λ 11 19 = (1 / 2 : ℝ) := by
  change Λ (Fin.castAdd 24 11) (Fin.castAdd 24 19) = (1 / 2 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (11 : Fin 24) = 19 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 19) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 19) = (0 : ℝ) := rfl
  have hj : j_lit (slot 11) (slot 19) = (-1 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 19) = (1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_11_25 : Λ 11 25 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 11) (Fin.natAdd 24 1) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 11) (slot 1) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 11) (fibre 1) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 11) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 1) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 1) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_11_29 : Λ 11 29 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 11) (Fin.natAdd 24 5) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 11) (slot 5) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 11) (fibre 5) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 11) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 5) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 5) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_11_34 : Λ 11 34 = (1 / 2 : ℝ) := by
  change Λ (Fin.castAdd 24 11) (Fin.natAdd 24 10) = (1 / 2 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 11) (slot 10) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 11) (fibre 10) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 11) (slot 10) = (1 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 10) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 10) = (-1 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 10) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_11_39 : Λ 11 39 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 11) (Fin.natAdd 24 15) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 11) (slot 15) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 11) (fibre 15) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 11) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 15) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 15) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_11_44 : Λ 11 44 = (-1 / 2 : ℝ) := by
  change Λ (Fin.castAdd 24 11) (Fin.natAdd 24 20) = (-1 / 2 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 11) (slot 20) = (-1 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 11) (fibre 20) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 11) (slot 20) = (0 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 20) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 20) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 20) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_12_2 : Λ 12 2 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 12) (Fin.castAdd 24 2) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (12 : Fin 24) = 2 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 2) = (0 : ℝ) := rfl
  have hj : j_lit (slot 12) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 2) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_12_4 : Λ 12 4 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 12) (Fin.castAdd 24 4) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (12 : Fin 24) = 4 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 4) = (0 : ℝ) := rfl
  have hj : j_lit (slot 12) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 4) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_12_11 : Λ 12 11 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 12) (Fin.castAdd 24 11) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (12 : Fin 24) = 11 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 11) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 11) = (0 : ℝ) := rfl
  have hj : j_lit (slot 12) (slot 11) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 11) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_12_12 : Λ 12 12 = (1 : ℝ) := by
  change Λ (Fin.castAdd 24 12) (Fin.castAdd 24 12) = (1 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (12 : Fin 24) = 12 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 12) = (0 : ℝ) := rfl
  have hj : j_lit (slot 12) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 12) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_12_19 : Λ 12 19 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 12) (Fin.castAdd 24 19) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (12 : Fin 24) = 19 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 19) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 19) = (0 : ℝ) := rfl
  have hj : j_lit (slot 12) (slot 19) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 19) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_12_25 : Λ 12 25 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 12) (Fin.natAdd 24 1) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 12) (slot 1) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 12) (fibre 1) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 12) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 1) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 1) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_12_29 : Λ 12 29 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 12) (Fin.natAdd 24 5) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 12) (slot 5) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 12) (fibre 5) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 12) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 5) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 5) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_12_34 : Λ 12 34 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 12) (Fin.natAdd 24 10) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 12) (slot 10) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 12) (fibre 10) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 12) (slot 10) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 10) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 10) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 10) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_12_39 : Λ 12 39 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 12) (Fin.natAdd 24 15) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 12) (slot 15) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 12) (fibre 15) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 12) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 15) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 15) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_12_44 : Λ 12 44 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 12) (Fin.natAdd 24 20) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 12) (slot 20) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 12) (fibre 20) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 12) (slot 20) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 20) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 20) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 20) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_19_2 : Λ 19 2 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 19) (Fin.castAdd 24 2) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (19 : Fin 24) = 2 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 2) = (0 : ℝ) := rfl
  have hj : j_lit (slot 19) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 2) = (-1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_19_4 : Λ 19 4 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 19) (Fin.castAdd 24 4) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (19 : Fin 24) = 4 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 4) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 19) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 4) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_19_11 : Λ 19 11 = (1 / 2 : ℝ) := by
  change Λ (Fin.castAdd 24 19) (Fin.castAdd 24 11) = (1 / 2 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (19 : Fin 24) = 11 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 11) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 11) = (0 : ℝ) := rfl
  have hj : j_lit (slot 19) (slot 11) = (1 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 11) = (-1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_19_12 : Λ 19 12 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 19) (Fin.castAdd 24 12) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (19 : Fin 24) = 12 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 12) = (0 : ℝ) := rfl
  have hj : j_lit (slot 19) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 12) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_19_19 : Λ 19 19 = (3 / 2 : ℝ) := by
  change Λ (Fin.castAdd 24 19) (Fin.castAdd 24 19) = (3 / 2 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (19 : Fin 24) = 19 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 19) = (-1 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 19) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 19) (slot 19) = (0 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 19) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_19_25 : Λ 19 25 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 19) (Fin.natAdd 24 1) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 19) (slot 1) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 19) (fibre 1) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 19) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 1) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 1) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_19_29 : Λ 19 29 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 19) (Fin.natAdd 24 5) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 19) (slot 5) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 19) (fibre 5) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 19) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 5) = (-1 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 5) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_19_34 : Λ 19 34 = (1 / 2 : ℝ) := by
  change Λ (Fin.castAdd 24 19) (Fin.natAdd 24 10) = (1 / 2 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 19) (slot 10) = (1 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 19) (fibre 10) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 19) (slot 10) = (0 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 10) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 10) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 10) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_19_39 : Λ 19 39 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 19) (Fin.natAdd 24 15) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 19) (slot 15) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 19) (fibre 15) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 19) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 15) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 15) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_19_44 : Λ 19 44 = (-1 / 2 : ℝ) := by
  change Λ (Fin.castAdd 24 19) (Fin.natAdd 24 20) = (-1 / 2 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 19) (slot 20) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 19) (fibre 20) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 19) (slot 20) = (1 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 20) = (-1 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 20) = (-1 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 20) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_25_2 : Λ 25 2 = (1 : ℝ) := by
  change Λ (Fin.natAdd 24 1) (Fin.castAdd 24 2) = (1 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 1) (slot 2) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 1) (fibre 2) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 1) (slot 2) = (1 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 2) = (-1 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 2) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_25_4 : Λ 25 4 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 1) (Fin.castAdd 24 4) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 1) (slot 4) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 1) (fibre 4) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 1) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 4) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 4) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_25_11 : Λ 25 11 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 1) (Fin.castAdd 24 11) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 1) (slot 11) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 1) (fibre 11) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 1) (slot 11) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 11) = (-1 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 11) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 11) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_25_12 : Λ 25 12 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 1) (Fin.castAdd 24 12) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 1) (slot 12) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 1) (fibre 12) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 1) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 12) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 12) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_25_19 : Λ 25 19 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 1) (Fin.castAdd 24 19) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 1) (slot 19) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 1) (fibre 19) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 1) (slot 19) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 19) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 19) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 19) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_25_25 : Λ 25 25 = (1 : ℝ) := by
  change Λ (Fin.natAdd 24 1) (Fin.natAdd 24 1) = (1 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (1 : Fin 24) = 1 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 1) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 1) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 1) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_25_29 : Λ 25 29 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 1) (Fin.natAdd 24 5) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (1 : Fin 24) = 5 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 5) = (0 : ℝ) := rfl
  have hj : j_lit (slot 1) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 5) = (-1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_25_34 : Λ 25 34 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 1) (Fin.natAdd 24 10) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (1 : Fin 24) = 10 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 10) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 10) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 1) (slot 10) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 10) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_25_39 : Λ 25 39 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 1) (Fin.natAdd 24 15) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (1 : Fin 24) = 15 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 15) = (0 : ℝ) := rfl
  have hj : j_lit (slot 1) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 15) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_25_44 : Λ 25 44 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 1) (Fin.natAdd 24 20) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (1 : Fin 24) = 20 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 20) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 20) = (0 : ℝ) := rfl
  have hj : j_lit (slot 1) (slot 20) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 20) = (-1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_29_2 : Λ 29 2 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 5) (Fin.castAdd 24 2) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 5) (slot 2) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 5) (fibre 2) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 5) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 2) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 2) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_29_4 : Λ 29 4 = (-1 : ℝ) := by
  change Λ (Fin.natAdd 24 5) (Fin.castAdd 24 4) = (-1 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 5) (slot 4) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 5) (fibre 4) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 5) (slot 4) = (1 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 4) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 4) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_29_11 : Λ 29 11 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 5) (Fin.castAdd 24 11) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 5) (slot 11) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 5) (fibre 11) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 5) (slot 11) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 11) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 11) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 11) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_29_12 : Λ 29 12 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 5) (Fin.castAdd 24 12) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 5) (slot 12) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 5) (fibre 12) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 5) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 12) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 12) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_29_19 : Λ 29 19 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 5) (Fin.castAdd 24 19) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 5) (slot 19) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 5) (fibre 19) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 5) (slot 19) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 19) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 19) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 19) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_29_25 : Λ 29 25 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 5) (Fin.natAdd 24 1) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (5 : Fin 24) = 1 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 1) = (0 : ℝ) := rfl
  have hj : j_lit (slot 5) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 1) = (1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_29_29 : Λ 29 29 = (1 : ℝ) := by
  change Λ (Fin.natAdd 24 5) (Fin.natAdd 24 5) = (1 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (5 : Fin 24) = 5 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 5) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 5) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 5) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_29_34 : Λ 29 34 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 5) (Fin.natAdd 24 10) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (5 : Fin 24) = 10 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 10) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 10) = (0 : ℝ) := rfl
  have hj : j_lit (slot 5) (slot 10) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 10) = (1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_29_39 : Λ 29 39 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 5) (Fin.natAdd 24 15) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (5 : Fin 24) = 15 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 15) = (0 : ℝ) := rfl
  have hj : j_lit (slot 5) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 15) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_29_44 : Λ 29 44 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 5) (Fin.natAdd 24 20) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (5 : Fin 24) = 20 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 20) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 20) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 5) (slot 20) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 20) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_34_2 : Λ 34 2 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 10) (Fin.castAdd 24 2) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 10) (slot 2) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 10) (fibre 2) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 10) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 2) = (-1 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 2) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_34_4 : Λ 34 4 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 10) (Fin.castAdd 24 4) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 10) (slot 4) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 10) (fibre 4) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 10) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 4) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 4) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_34_11 : Λ 34 11 = (1 / 2 : ℝ) := by
  change Λ (Fin.natAdd 24 10) (Fin.castAdd 24 11) = (1 / 2 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 10) (slot 11) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 10) (fibre 11) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 10) (slot 11) = (1 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 11) = (-1 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 11) = (-1 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 11) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_34_12 : Λ 34 12 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 10) (Fin.castAdd 24 12) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 10) (slot 12) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 10) (fibre 12) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 10) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 12) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 12) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_34_19 : Λ 34 19 = (1 / 2 : ℝ) := by
  change Λ (Fin.natAdd 24 10) (Fin.castAdd 24 19) = (1 / 2 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 10) (slot 19) = (-1 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 10) (fibre 19) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 10) (slot 19) = (0 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 19) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 19) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 19) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_34_25 : Λ 34 25 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 10) (Fin.natAdd 24 1) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (10 : Fin 24) = 1 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 1) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 10) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 1) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_34_29 : Λ 34 29 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 10) (Fin.natAdd 24 5) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (10 : Fin 24) = 5 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 5) = (0 : ℝ) := rfl
  have hj : j_lit (slot 10) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 5) = (-1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_34_34 : Λ 34 34 = (3 / 2 : ℝ) := by
  change Λ (Fin.natAdd 24 10) (Fin.natAdd 24 10) = (3 / 2 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (10 : Fin 24) = 10 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 10) = (-1 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 10) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 10) (slot 10) = (0 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 10) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_34_39 : Λ 34 39 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 10) (Fin.natAdd 24 15) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (10 : Fin 24) = 15 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 15) = (0 : ℝ) := rfl
  have hj : j_lit (slot 10) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 15) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_34_44 : Λ 34 44 = (-1 / 2 : ℝ) := by
  change Λ (Fin.natAdd 24 10) (Fin.natAdd 24 20) = (-1 / 2 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (10 : Fin 24) = 20 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 20) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 20) = (0 : ℝ) := rfl
  have hj : j_lit (slot 10) (slot 20) = (-1 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 20) = (-1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_39_2 : Λ 39 2 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 15) (Fin.castAdd 24 2) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 15) (slot 2) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 15) (fibre 2) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 15) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 2) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 2) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_39_4 : Λ 39 4 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 15) (Fin.castAdd 24 4) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 15) (slot 4) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 15) (fibre 4) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 15) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 4) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 4) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_39_11 : Λ 39 11 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 15) (Fin.castAdd 24 11) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 15) (slot 11) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 15) (fibre 11) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 15) (slot 11) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 11) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 11) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 11) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_39_12 : Λ 39 12 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 15) (Fin.castAdd 24 12) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 15) (slot 12) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 15) (fibre 12) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 15) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 12) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 12) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_39_19 : Λ 39 19 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 15) (Fin.castAdd 24 19) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 15) (slot 19) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 15) (fibre 19) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 15) (slot 19) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 19) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 19) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 19) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_39_25 : Λ 39 25 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 15) (Fin.natAdd 24 1) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (15 : Fin 24) = 1 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 1) = (0 : ℝ) := rfl
  have hj : j_lit (slot 15) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 1) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_39_29 : Λ 39 29 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 15) (Fin.natAdd 24 5) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (15 : Fin 24) = 5 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 5) = (0 : ℝ) := rfl
  have hj : j_lit (slot 15) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 5) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_39_34 : Λ 39 34 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 15) (Fin.natAdd 24 10) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (15 : Fin 24) = 10 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 10) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 10) = (0 : ℝ) := rfl
  have hj : j_lit (slot 15) (slot 10) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 10) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_39_39 : Λ 39 39 = (1 : ℝ) := by
  change Λ (Fin.natAdd 24 15) (Fin.natAdd 24 15) = (1 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (15 : Fin 24) = 15 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 15) = (0 : ℝ) := rfl
  have hj : j_lit (slot 15) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 15) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_39_44 : Λ 39 44 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 15) (Fin.natAdd 24 20) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (15 : Fin 24) = 20 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 20) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 20) = (0 : ℝ) := rfl
  have hj : j_lit (slot 15) (slot 20) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 20) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_44_2 : Λ 44 2 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 20) (Fin.castAdd 24 2) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 20) (slot 2) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 20) (fibre 2) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 20) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 2) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 2) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_44_4 : Λ 44 4 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 20) (Fin.castAdd 24 4) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 20) (slot 4) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 20) (fibre 4) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 20) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 4) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 4) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_44_11 : Λ 44 11 = (-1 / 2 : ℝ) := by
  change Λ (Fin.natAdd 24 20) (Fin.castAdd 24 11) = (-1 / 2 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 20) (slot 11) = (1 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 20) (fibre 11) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 20) (slot 11) = (0 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 11) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 11) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 11) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_44_12 : Λ 44 12 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 20) (Fin.castAdd 24 12) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 20) (slot 12) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 20) (fibre 12) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 20) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 12) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 12) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_44_19 : Λ 44 19 = (-1 / 2 : ℝ) := by
  change Λ (Fin.natAdd 24 20) (Fin.castAdd 24 19) = (-1 / 2 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 20) (slot 19) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 20) (fibre 19) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 20) (slot 19) = (1 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 19) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 19) = (-1 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 19) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_44_25 : Λ 44 25 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 20) (Fin.natAdd 24 1) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (20 : Fin 24) = 1 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 1) = (0 : ℝ) := rfl
  have hj : j_lit (slot 20) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 1) = (1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_44_29 : Λ 44 29 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 20) (Fin.natAdd 24 5) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (20 : Fin 24) = 5 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 5) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 20) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 5) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_44_34 : Λ 44 34 = (-1 / 2 : ℝ) := by
  change Λ (Fin.natAdd 24 20) (Fin.natAdd 24 10) = (-1 / 2 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (20 : Fin 24) = 10 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 10) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 10) = (0 : ℝ) := rfl
  have hj : j_lit (slot 20) (slot 10) = (1 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 10) = (1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_44_39 : Λ 44 39 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 20) (Fin.natAdd 24 15) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (20 : Fin 24) = 15 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 15) = (0 : ℝ) := rfl
  have hj : j_lit (slot 20) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 15) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_44_44 : Λ 44 44 = (3 / 2 : ℝ) := by
  change Λ (Fin.natAdd 24 20) (Fin.natAdd 24 20) = (3 / 2 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (20 : Fin 24) = 20 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 20) = (-1 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 20) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 20) (slot 20) = (0 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 20) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_1_1 : Λ 1 1 = (1 : ℝ) := by
  change Λ (Fin.castAdd 24 1) (Fin.castAdd 24 1) = (1 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (1 : Fin 24) = 1 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 1) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 1) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 1) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_1_5 : Λ 1 5 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 1) (Fin.castAdd 24 5) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (1 : Fin 24) = 5 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 5) = (0 : ℝ) := rfl
  have hj : j_lit (slot 1) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 5) = (-1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_1_10 : Λ 1 10 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 1) (Fin.castAdd 24 10) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (1 : Fin 24) = 10 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 10) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 10) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 1) (slot 10) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 10) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_1_15 : Λ 1 15 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 1) (Fin.castAdd 24 15) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (1 : Fin 24) = 15 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 15) = (0 : ℝ) := rfl
  have hj : j_lit (slot 1) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 15) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_1_20 : Λ 1 20 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 1) (Fin.castAdd 24 20) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (1 : Fin 24) = 20 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 20) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 20) = (0 : ℝ) := rfl
  have hj : j_lit (slot 1) (slot 20) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 20) = (-1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_1_26 : Λ 1 26 = (-1 : ℝ) := by
  change Λ (Fin.castAdd 24 1) (Fin.natAdd 24 2) = (-1 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 1) (slot 2) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 1) (fibre 2) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 1) (slot 2) = (1 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 2) = (-1 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 2) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_1_28 : Λ 1 28 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 1) (Fin.natAdd 24 4) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 1) (slot 4) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 1) (fibre 4) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 1) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 4) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 4) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_1_35 : Λ 1 35 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 1) (Fin.natAdd 24 11) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 1) (slot 11) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 1) (fibre 11) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 1) (slot 11) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 11) = (-1 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 11) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 11) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_1_36 : Λ 1 36 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 1) (Fin.natAdd 24 12) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 1) (slot 12) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 1) (fibre 12) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 1) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 12) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 12) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_1_43 : Λ 1 43 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 1) (Fin.natAdd 24 19) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 1) (slot 19) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 1) (fibre 19) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 1) (slot 19) = (0 : ℝ) := rfl
  have hadT : adT (fibre 1) (fibre 19) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 1) (slot 19) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 1) (fibre 19) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_5_1 : Λ 5 1 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 5) (Fin.castAdd 24 1) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (5 : Fin 24) = 1 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 1) = (0 : ℝ) := rfl
  have hj : j_lit (slot 5) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 1) = (1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_5_5 : Λ 5 5 = (1 : ℝ) := by
  change Λ (Fin.castAdd 24 5) (Fin.castAdd 24 5) = (1 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (5 : Fin 24) = 5 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 5) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 5) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 5) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_5_10 : Λ 5 10 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 5) (Fin.castAdd 24 10) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (5 : Fin 24) = 10 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 10) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 10) = (0 : ℝ) := rfl
  have hj : j_lit (slot 5) (slot 10) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 10) = (1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_5_15 : Λ 5 15 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 5) (Fin.castAdd 24 15) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (5 : Fin 24) = 15 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 15) = (0 : ℝ) := rfl
  have hj : j_lit (slot 5) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 15) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_5_20 : Λ 5 20 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 5) (Fin.castAdd 24 20) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (5 : Fin 24) = 20 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 20) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 20) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 5) (slot 20) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 20) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_5_26 : Λ 5 26 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 5) (Fin.natAdd 24 2) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 5) (slot 2) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 5) (fibre 2) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 5) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 2) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 2) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_5_28 : Λ 5 28 = (1 : ℝ) := by
  change Λ (Fin.castAdd 24 5) (Fin.natAdd 24 4) = (1 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 5) (slot 4) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 5) (fibre 4) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 5) (slot 4) = (1 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 4) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 4) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_5_35 : Λ 5 35 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 5) (Fin.natAdd 24 11) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 5) (slot 11) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 5) (fibre 11) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 5) (slot 11) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 11) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 11) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 11) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_5_36 : Λ 5 36 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 5) (Fin.natAdd 24 12) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 5) (slot 12) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 5) (fibre 12) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 5) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 12) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 12) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_5_43 : Λ 5 43 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 5) (Fin.natAdd 24 19) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 5) (slot 19) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 5) (fibre 19) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 5) (slot 19) = (0 : ℝ) := rfl
  have hadT : adT (fibre 5) (fibre 19) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 5) (slot 19) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 5) (fibre 19) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_10_1 : Λ 10 1 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 10) (Fin.castAdd 24 1) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (10 : Fin 24) = 1 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 1) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 10) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 1) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_10_5 : Λ 10 5 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 10) (Fin.castAdd 24 5) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (10 : Fin 24) = 5 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 5) = (0 : ℝ) := rfl
  have hj : j_lit (slot 10) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 5) = (-1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_10_10 : Λ 10 10 = (3 / 2 : ℝ) := by
  change Λ (Fin.castAdd 24 10) (Fin.castAdd 24 10) = (3 / 2 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (10 : Fin 24) = 10 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 10) = (-1 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 10) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 10) (slot 10) = (0 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 10) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_10_15 : Λ 10 15 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 10) (Fin.castAdd 24 15) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (10 : Fin 24) = 15 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 15) = (0 : ℝ) := rfl
  have hj : j_lit (slot 10) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 15) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_10_20 : Λ 10 20 = (-1 / 2 : ℝ) := by
  change Λ (Fin.castAdd 24 10) (Fin.castAdd 24 20) = (-1 / 2 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (10 : Fin 24) = 20 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 20) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 20) = (0 : ℝ) := rfl
  have hj : j_lit (slot 10) (slot 20) = (-1 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 20) = (-1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_10_26 : Λ 10 26 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 10) (Fin.natAdd 24 2) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 10) (slot 2) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 10) (fibre 2) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 10) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 2) = (-1 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 2) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_10_28 : Λ 10 28 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 10) (Fin.natAdd 24 4) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 10) (slot 4) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 10) (fibre 4) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 10) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 4) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 4) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_10_35 : Λ 10 35 = (-1 / 2 : ℝ) := by
  change Λ (Fin.castAdd 24 10) (Fin.natAdd 24 11) = (-1 / 2 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 10) (slot 11) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 10) (fibre 11) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 10) (slot 11) = (1 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 11) = (-1 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 11) = (-1 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 11) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_10_36 : Λ 10 36 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 10) (Fin.natAdd 24 12) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 10) (slot 12) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 10) (fibre 12) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 10) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 12) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 12) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_10_43 : Λ 10 43 = (-1 / 2 : ℝ) := by
  change Λ (Fin.castAdd 24 10) (Fin.natAdd 24 19) = (-1 / 2 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 10) (slot 19) = (-1 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 10) (fibre 19) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 10) (slot 19) = (0 : ℝ) := rfl
  have hadT : adT (fibre 10) (fibre 19) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 10) (slot 19) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 10) (fibre 19) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_15_1 : Λ 15 1 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 15) (Fin.castAdd 24 1) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (15 : Fin 24) = 1 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 1) = (0 : ℝ) := rfl
  have hj : j_lit (slot 15) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 1) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_15_5 : Λ 15 5 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 15) (Fin.castAdd 24 5) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (15 : Fin 24) = 5 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 5) = (0 : ℝ) := rfl
  have hj : j_lit (slot 15) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 5) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_15_10 : Λ 15 10 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 15) (Fin.castAdd 24 10) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (15 : Fin 24) = 10 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 10) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 10) = (0 : ℝ) := rfl
  have hj : j_lit (slot 15) (slot 10) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 10) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_15_15 : Λ 15 15 = (1 : ℝ) := by
  change Λ (Fin.castAdd 24 15) (Fin.castAdd 24 15) = (1 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (15 : Fin 24) = 15 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 15) = (0 : ℝ) := rfl
  have hj : j_lit (slot 15) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 15) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_15_20 : Λ 15 20 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 15) (Fin.castAdd 24 20) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (15 : Fin 24) = 20 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 20) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 20) = (0 : ℝ) := rfl
  have hj : j_lit (slot 15) (slot 20) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 20) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_15_26 : Λ 15 26 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 15) (Fin.natAdd 24 2) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 15) (slot 2) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 15) (fibre 2) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 15) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 2) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 2) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_15_28 : Λ 15 28 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 15) (Fin.natAdd 24 4) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 15) (slot 4) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 15) (fibre 4) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 15) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 4) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 4) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_15_35 : Λ 15 35 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 15) (Fin.natAdd 24 11) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 15) (slot 11) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 15) (fibre 11) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 15) (slot 11) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 11) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 11) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 11) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_15_36 : Λ 15 36 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 15) (Fin.natAdd 24 12) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 15) (slot 12) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 15) (fibre 12) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 15) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 12) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 12) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_15_43 : Λ 15 43 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 15) (Fin.natAdd 24 19) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 15) (slot 19) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 15) (fibre 19) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 15) (slot 19) = (0 : ℝ) := rfl
  have hadT : adT (fibre 15) (fibre 19) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 15) (slot 19) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 15) (fibre 19) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_20_1 : Λ 20 1 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 20) (Fin.castAdd 24 1) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (20 : Fin 24) = 1 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 1) = (0 : ℝ) := rfl
  have hj : j_lit (slot 20) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 1) = (1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_20_5 : Λ 20 5 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 20) (Fin.castAdd 24 5) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (20 : Fin 24) = 5 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 5) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 20) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 5) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_20_10 : Λ 20 10 = (-1 / 2 : ℝ) := by
  change Λ (Fin.castAdd 24 20) (Fin.castAdd 24 10) = (-1 / 2 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (20 : Fin 24) = 10 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 10) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 10) = (0 : ℝ) := rfl
  have hj : j_lit (slot 20) (slot 10) = (1 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 10) = (1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_20_15 : Λ 20 15 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 20) (Fin.castAdd 24 15) = (0 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (20 : Fin 24) = 15 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 15) = (0 : ℝ) := rfl
  have hj : j_lit (slot 20) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 15) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_20_20 : Λ 20 20 = (3 / 2 : ℝ) := by
  change Λ (Fin.castAdd 24 20) (Fin.castAdd 24 20) = (3 / 2 : ℝ)
  rw [lambda_rr_kr]
  unfold kr
  have heq : (if (20 : Fin 24) = 20 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 20) = (-1 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 20) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 20) (slot 20) = (0 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 20) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_20_26 : Λ 20 26 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 20) (Fin.natAdd 24 2) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 20) (slot 2) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 20) (fibre 2) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 20) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 2) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 2) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_20_28 : Λ 20 28 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 20) (Fin.natAdd 24 4) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 20) (slot 4) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 20) (fibre 4) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 20) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 4) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 4) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_20_35 : Λ 20 35 = (1 / 2 : ℝ) := by
  change Λ (Fin.castAdd 24 20) (Fin.natAdd 24 11) = (1 / 2 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 20) (slot 11) = (1 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 20) (fibre 11) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 20) (slot 11) = (0 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 11) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 11) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 11) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_20_36 : Λ 20 36 = (0 : ℝ) := by
  change Λ (Fin.castAdd 24 20) (Fin.natAdd 24 12) = (0 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 20) (slot 12) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 20) (fibre 12) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 20) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 12) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 12) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_20_43 : Λ 20 43 = (1 / 2 : ℝ) := by
  change Λ (Fin.castAdd 24 20) (Fin.natAdd 24 19) = (1 / 2 : ℝ)
  rw [lambda_ri_kr]
  unfold kr
  have hj : j_lit (slot 20) (slot 19) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 20) (fibre 19) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 20) (slot 19) = (1 : ℝ) := rfl
  have hadT : adT (fibre 20) (fibre 19) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 20) (slot 19) = (-1 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 20) (fibre 19) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_26_1 : Λ 26 1 = (-1 : ℝ) := by
  change Λ (Fin.natAdd 24 2) (Fin.castAdd 24 1) = (-1 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 2) (slot 1) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 2) (fibre 1) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 2) (slot 1) = (1 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 1) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 1) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_26_5 : Λ 26 5 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 2) (Fin.castAdd 24 5) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 2) (slot 5) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 2) (fibre 5) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 2) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 5) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 5) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_26_10 : Λ 26 10 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 2) (Fin.castAdd 24 10) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 2) (slot 10) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 2) (fibre 10) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 2) (slot 10) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 10) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 10) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 10) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_26_15 : Λ 26 15 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 2) (Fin.castAdd 24 15) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 2) (slot 15) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 2) (fibre 15) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 2) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 15) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 15) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_26_20 : Λ 26 20 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 2) (Fin.castAdd 24 20) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 2) (slot 20) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 2) (fibre 20) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 2) (slot 20) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 20) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 20) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 20) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_26_26 : Λ 26 26 = (1 : ℝ) := by
  change Λ (Fin.natAdd 24 2) (Fin.natAdd 24 2) = (1 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (2 : Fin 24) = 2 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 2) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 2) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 2) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_26_28 : Λ 26 28 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 2) (Fin.natAdd 24 4) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (2 : Fin 24) = 4 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 4) = (0 : ℝ) := rfl
  have hj : j_lit (slot 2) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 4) = (1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_26_35 : Λ 26 35 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 2) (Fin.natAdd 24 11) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (2 : Fin 24) = 11 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 11) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 11) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 2) (slot 11) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 11) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_26_36 : Λ 26 36 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 2) (Fin.natAdd 24 12) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (2 : Fin 24) = 12 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 12) = (0 : ℝ) := rfl
  have hj : j_lit (slot 2) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 12) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_26_43 : Λ 26 43 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 2) (Fin.natAdd 24 19) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (2 : Fin 24) = 19 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 2) (slot 19) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 2) (fibre 19) = (0 : ℝ) := rfl
  have hj : j_lit (slot 2) (slot 19) = (0 : ℝ) := rfl
  have hadT : adT (fibre 2) (fibre 19) = (1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_28_1 : Λ 28 1 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 4) (Fin.castAdd 24 1) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 4) (slot 1) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 4) (fibre 1) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 4) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 1) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 1) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_28_5 : Λ 28 5 = (1 : ℝ) := by
  change Λ (Fin.natAdd 24 4) (Fin.castAdd 24 5) = (1 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 4) (slot 5) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 4) (fibre 5) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 4) (slot 5) = (1 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 5) = (-1 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 5) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_28_10 : Λ 28 10 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 4) (Fin.castAdd 24 10) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 4) (slot 10) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 4) (fibre 10) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 4) (slot 10) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 10) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 10) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 10) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_28_15 : Λ 28 15 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 4) (Fin.castAdd 24 15) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 4) (slot 15) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 4) (fibre 15) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 4) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 15) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 15) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_28_20 : Λ 28 20 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 4) (Fin.castAdd 24 20) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 4) (slot 20) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 4) (fibre 20) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 4) (slot 20) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 20) = (-1 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 20) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 20) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_28_26 : Λ 28 26 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 4) (Fin.natAdd 24 2) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (4 : Fin 24) = 2 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 2) = (0 : ℝ) := rfl
  have hj : j_lit (slot 4) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 2) = (-1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_28_28 : Λ 28 28 = (1 : ℝ) := by
  change Λ (Fin.natAdd 24 4) (Fin.natAdd 24 4) = (1 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (4 : Fin 24) = 4 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 4) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 4) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 4) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_28_35 : Λ 28 35 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 4) (Fin.natAdd 24 11) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (4 : Fin 24) = 11 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 11) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 11) = (0 : ℝ) := rfl
  have hj : j_lit (slot 4) (slot 11) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 11) = (-1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_28_36 : Λ 28 36 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 4) (Fin.natAdd 24 12) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (4 : Fin 24) = 12 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 12) = (0 : ℝ) := rfl
  have hj : j_lit (slot 4) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 12) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_28_43 : Λ 28 43 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 4) (Fin.natAdd 24 19) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (4 : Fin 24) = 19 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 4) (slot 19) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 4) (fibre 19) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 4) (slot 19) = (0 : ℝ) := rfl
  have hadT : adT (fibre 4) (fibre 19) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_35_1 : Λ 35 1 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 11) (Fin.castAdd 24 1) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 11) (slot 1) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 11) (fibre 1) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 11) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 1) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 1) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_35_5 : Λ 35 5 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 11) (Fin.castAdd 24 5) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 11) (slot 5) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 11) (fibre 5) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 11) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 5) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 5) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_35_10 : Λ 35 10 = (-1 / 2 : ℝ) := by
  change Λ (Fin.natAdd 24 11) (Fin.castAdd 24 10) = (-1 / 2 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 11) (slot 10) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 11) (fibre 10) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 11) (slot 10) = (1 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 10) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 10) = (-1 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 10) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_35_15 : Λ 35 15 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 11) (Fin.castAdd 24 15) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 11) (slot 15) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 11) (fibre 15) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 11) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 15) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 15) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_35_20 : Λ 35 20 = (1 / 2 : ℝ) := by
  change Λ (Fin.natAdd 24 11) (Fin.castAdd 24 20) = (1 / 2 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 11) (slot 20) = (-1 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 11) (fibre 20) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 11) (slot 20) = (0 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 20) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 20) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 20) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_35_26 : Λ 35 26 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 11) (Fin.natAdd 24 2) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (11 : Fin 24) = 2 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 2) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 11) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 2) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_35_28 : Λ 35 28 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 11) (Fin.natAdd 24 4) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (11 : Fin 24) = 4 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 4) = (0 : ℝ) := rfl
  have hj : j_lit (slot 11) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 4) = (1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_35_35 : Λ 35 35 = (3 / 2 : ℝ) := by
  change Λ (Fin.natAdd 24 11) (Fin.natAdd 24 11) = (3 / 2 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (11 : Fin 24) = 11 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 11) = (-1 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 11) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 11) (slot 11) = (0 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 11) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_35_36 : Λ 35 36 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 11) (Fin.natAdd 24 12) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (11 : Fin 24) = 12 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 12) = (0 : ℝ) := rfl
  have hj : j_lit (slot 11) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 12) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_35_43 : Λ 35 43 = (1 / 2 : ℝ) := by
  change Λ (Fin.natAdd 24 11) (Fin.natAdd 24 19) = (1 / 2 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (11 : Fin 24) = 19 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 11) (slot 19) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 11) (fibre 19) = (0 : ℝ) := rfl
  have hj : j_lit (slot 11) (slot 19) = (-1 : ℝ) := rfl
  have hadT : adT (fibre 11) (fibre 19) = (1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_36_1 : Λ 36 1 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 12) (Fin.castAdd 24 1) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 12) (slot 1) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 12) (fibre 1) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 12) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 1) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 1) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_36_5 : Λ 36 5 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 12) (Fin.castAdd 24 5) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 12) (slot 5) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 12) (fibre 5) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 12) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 5) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 5) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_36_10 : Λ 36 10 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 12) (Fin.castAdd 24 10) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 12) (slot 10) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 12) (fibre 10) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 12) (slot 10) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 10) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 10) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 10) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_36_15 : Λ 36 15 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 12) (Fin.castAdd 24 15) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 12) (slot 15) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 12) (fibre 15) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 12) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 15) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 15) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_36_20 : Λ 36 20 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 12) (Fin.castAdd 24 20) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 12) (slot 20) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 12) (fibre 20) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 12) (slot 20) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 20) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 20) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 20) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_36_26 : Λ 36 26 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 12) (Fin.natAdd 24 2) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (12 : Fin 24) = 2 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 2) = (0 : ℝ) := rfl
  have hj : j_lit (slot 12) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 2) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_36_28 : Λ 36 28 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 12) (Fin.natAdd 24 4) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (12 : Fin 24) = 4 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 4) = (0 : ℝ) := rfl
  have hj : j_lit (slot 12) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 4) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_36_35 : Λ 36 35 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 12) (Fin.natAdd 24 11) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (12 : Fin 24) = 11 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 11) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 11) = (0 : ℝ) := rfl
  have hj : j_lit (slot 12) (slot 11) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 11) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_36_36 : Λ 36 36 = (1 : ℝ) := by
  change Λ (Fin.natAdd 24 12) (Fin.natAdd 24 12) = (1 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (12 : Fin 24) = 12 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 12) = (0 : ℝ) := rfl
  have hj : j_lit (slot 12) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 12) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_36_43 : Λ 36 43 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 12) (Fin.natAdd 24 19) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (12 : Fin 24) = 19 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 12) (slot 19) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 12) (fibre 19) = (0 : ℝ) := rfl
  have hj : j_lit (slot 12) (slot 19) = (0 : ℝ) := rfl
  have hadT : adT (fibre 12) (fibre 19) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_43_1 : Λ 43 1 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 19) (Fin.castAdd 24 1) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 19) (slot 1) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 19) (fibre 1) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 19) (slot 1) = (0 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 1) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 1) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 1) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_43_5 : Λ 43 5 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 19) (Fin.castAdd 24 5) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 19) (slot 5) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 19) (fibre 5) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 19) (slot 5) = (0 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 5) = (-1 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 5) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 5) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_43_10 : Λ 43 10 = (-1 / 2 : ℝ) := by
  change Λ (Fin.natAdd 24 19) (Fin.castAdd 24 10) = (-1 / 2 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 19) (slot 10) = (1 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 19) (fibre 10) = (1 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 19) (slot 10) = (0 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 10) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 10) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 10) = (-1 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_43_15 : Λ 43 15 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 19) (Fin.castAdd 24 15) = (0 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 19) (slot 15) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 19) (fibre 15) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 19) (slot 15) = (0 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 15) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 15) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 15) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_43_20 : Λ 43 20 = (1 / 2 : ℝ) := by
  change Λ (Fin.natAdd 24 19) (Fin.castAdd 24 20) = (1 / 2 : ℝ)
  rw [lambda_ir_kr]
  unfold kr
  have hj : j_lit (slot 19) (slot 20) = (0 : ℝ) := rfl
  have hone3 : (1 : Mat3) (fibre 19) (fibre 20) = (0 : ℝ) := rfl
  have hone8 : (1 : Mat8) (slot 19) (slot 20) = (1 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 20) = (-1 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 20) = (-1 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 20) = (0 : ℝ) := rfl
  rw [hj, hone3, hone8, hadT, hj2, hadT2]
  norm_num

theorem Lam_43_26 : Λ 43 26 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 19) (Fin.natAdd 24 2) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (19 : Fin 24) = 2 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 2) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 2) = (0 : ℝ) := rfl
  have hj : j_lit (slot 19) (slot 2) = (0 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 2) = (-1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_43_28 : Λ 43 28 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 19) (Fin.natAdd 24 4) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (19 : Fin 24) = 4 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 4) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 4) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 19) (slot 4) = (0 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 4) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_43_35 : Λ 43 35 = (1 / 2 : ℝ) := by
  change Λ (Fin.natAdd 24 19) (Fin.natAdd 24 11) = (1 / 2 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (19 : Fin 24) = 11 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 11) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 11) = (0 : ℝ) := rfl
  have hj : j_lit (slot 19) (slot 11) = (1 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 11) = (-1 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_43_36 : Λ 43 36 = (0 : ℝ) := by
  change Λ (Fin.natAdd 24 19) (Fin.natAdd 24 12) = (0 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (19 : Fin 24) = 12 then (1 : ℝ) else 0) = (0 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 12) = (0 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 12) = (0 : ℝ) := rfl
  have hj : j_lit (slot 19) (slot 12) = (0 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 12) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem Lam_43_43 : Λ 43 43 = (3 / 2 : ℝ) := by
  change Λ (Fin.natAdd 24 19) (Fin.natAdd 24 19) = (3 / 2 : ℝ)
  rw [lambda_ii_kr]
  unfold kr
  have heq : (if (19 : Fin 24) = 19 then (1 : ℝ) else 0) = (1 : ℝ) := rfl
  have hj2 : j2_lit (slot 19) (slot 19) = (-1 : ℝ) := rfl
  have hadT2 : adT2_lit (fibre 19) (fibre 19) = (-1 : ℝ) := rfl
  have hj : j_lit (slot 19) (slot 19) = (0 : ℝ) := rfl
  have hadT : adT (fibre 19) (fibre 19) = (0 : ℝ) := rfl
  rw [heq, hj2, hadT2, hj, hadT]
  norm_num

theorem LA_4_2 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 4 2 = A_loc z 2 1 0 - A_loc z 2 6 0 + (1 : ℝ) * A_loc z 2 1 0 + (1 : ℝ) * A_loc z 2 1 5 := by
  rw [Matrix.add_apply, Lambda_mul_row4, A48_eq_embed]
  have h1 : embed (A_loc z) 4 2 = A_loc z 2 1 0 := (embed_row4_ite (A_loc z) 2).trans rfl
  have h2 : embed (A_loc z) 29 2 = A_loc z 2 6 0 := (embed_row29_ite (A_loc z) 2).trans rfl
  have h3 : (embed (A_loc z) * Λ) 4 2 =
      A_loc z 2 1 0 * Λ 2 2 + A_loc z 2 1 1 * Λ 4 2 + A_loc z 2 1 2 * Λ 11 2 +
      A_loc z 2 1 3 * Λ 12 2 + A_loc z 2 1 4 * Λ 19 2 + A_loc z 2 1 5 * Λ 25 2 +
      A_loc z 2 1 6 * Λ 29 2 + A_loc z 2 1 7 * Λ 34 2 + A_loc z 2 1 8 * Λ 39 2 +
      A_loc z 2 1 9 * Λ 44 2 := embed_row4_sum (A_loc z) (fun m => Λ m 2)
  rw [h1, h2, h3, Lam_2_2, Lam_4_2, Lam_11_2, Lam_12_2, Lam_19_2, Lam_25_2, Lam_29_2, Lam_34_2, Lam_39_2, Lam_44_2]
  ring

theorem LA_4_4 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 4 4 = A_loc z 2 1 1 - A_loc z 2 6 1 + (1 : ℝ) * A_loc z 2 1 1 + (-1 : ℝ) * A_loc z 2 1 6 := by
  rw [Matrix.add_apply, Lambda_mul_row4, A48_eq_embed]
  have h1 : embed (A_loc z) 4 4 = A_loc z 2 1 1 := (embed_row4_ite (A_loc z) 4).trans rfl
  have h2 : embed (A_loc z) 29 4 = A_loc z 2 6 1 := (embed_row29_ite (A_loc z) 4).trans rfl
  have h3 : (embed (A_loc z) * Λ) 4 4 =
      A_loc z 2 1 0 * Λ 2 4 + A_loc z 2 1 1 * Λ 4 4 + A_loc z 2 1 2 * Λ 11 4 +
      A_loc z 2 1 3 * Λ 12 4 + A_loc z 2 1 4 * Λ 19 4 + A_loc z 2 1 5 * Λ 25 4 +
      A_loc z 2 1 6 * Λ 29 4 + A_loc z 2 1 7 * Λ 34 4 + A_loc z 2 1 8 * Λ 39 4 +
      A_loc z 2 1 9 * Λ 44 4 := embed_row4_sum (A_loc z) (fun m => Λ m 4)
  rw [h1, h2, h3, Lam_2_4, Lam_4_4, Lam_11_4, Lam_12_4, Lam_19_4, Lam_25_4, Lam_29_4, Lam_34_4, Lam_39_4, Lam_44_4]
  ring

theorem LA_4_11 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 4 11 = A_loc z 2 1 2 - A_loc z 2 6 2 + (3 / 2 : ℝ) * A_loc z 2 1 2 + (1 / 2 : ℝ) * A_loc z 2 1 4 + (1 / 2 : ℝ) * A_loc z 2 1 7 + (-1 / 2 : ℝ) * A_loc z 2 1 9 := by
  rw [Matrix.add_apply, Lambda_mul_row4, A48_eq_embed]
  have h1 : embed (A_loc z) 4 11 = A_loc z 2 1 2 := (embed_row4_ite (A_loc z) 11).trans rfl
  have h2 : embed (A_loc z) 29 11 = A_loc z 2 6 2 := (embed_row29_ite (A_loc z) 11).trans rfl
  have h3 : (embed (A_loc z) * Λ) 4 11 =
      A_loc z 2 1 0 * Λ 2 11 + A_loc z 2 1 1 * Λ 4 11 + A_loc z 2 1 2 * Λ 11 11 +
      A_loc z 2 1 3 * Λ 12 11 + A_loc z 2 1 4 * Λ 19 11 + A_loc z 2 1 5 * Λ 25 11 +
      A_loc z 2 1 6 * Λ 29 11 + A_loc z 2 1 7 * Λ 34 11 + A_loc z 2 1 8 * Λ 39 11 +
      A_loc z 2 1 9 * Λ 44 11 := embed_row4_sum (A_loc z) (fun m => Λ m 11)
  rw [h1, h2, h3, Lam_2_11, Lam_4_11, Lam_11_11, Lam_12_11, Lam_19_11, Lam_25_11, Lam_29_11, Lam_34_11, Lam_39_11, Lam_44_11]
  ring

theorem LA_4_12 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 4 12 = A_loc z 2 1 3 - A_loc z 2 6 3 + (1 : ℝ) * A_loc z 2 1 3 := by
  rw [Matrix.add_apply, Lambda_mul_row4, A48_eq_embed]
  have h1 : embed (A_loc z) 4 12 = A_loc z 2 1 3 := (embed_row4_ite (A_loc z) 12).trans rfl
  have h2 : embed (A_loc z) 29 12 = A_loc z 2 6 3 := (embed_row29_ite (A_loc z) 12).trans rfl
  have h3 : (embed (A_loc z) * Λ) 4 12 =
      A_loc z 2 1 0 * Λ 2 12 + A_loc z 2 1 1 * Λ 4 12 + A_loc z 2 1 2 * Λ 11 12 +
      A_loc z 2 1 3 * Λ 12 12 + A_loc z 2 1 4 * Λ 19 12 + A_loc z 2 1 5 * Λ 25 12 +
      A_loc z 2 1 6 * Λ 29 12 + A_loc z 2 1 7 * Λ 34 12 + A_loc z 2 1 8 * Λ 39 12 +
      A_loc z 2 1 9 * Λ 44 12 := embed_row4_sum (A_loc z) (fun m => Λ m 12)
  rw [h1, h2, h3, Lam_2_12, Lam_4_12, Lam_11_12, Lam_12_12, Lam_19_12, Lam_25_12, Lam_29_12, Lam_34_12, Lam_39_12, Lam_44_12]
  ring

theorem LA_4_19 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 4 19 = A_loc z 2 1 4 - A_loc z 2 6 4 + (1 / 2 : ℝ) * A_loc z 2 1 2 + (3 / 2 : ℝ) * A_loc z 2 1 4 + (1 / 2 : ℝ) * A_loc z 2 1 7 + (-1 / 2 : ℝ) * A_loc z 2 1 9 := by
  rw [Matrix.add_apply, Lambda_mul_row4, A48_eq_embed]
  have h1 : embed (A_loc z) 4 19 = A_loc z 2 1 4 := (embed_row4_ite (A_loc z) 19).trans rfl
  have h2 : embed (A_loc z) 29 19 = A_loc z 2 6 4 := (embed_row29_ite (A_loc z) 19).trans rfl
  have h3 : (embed (A_loc z) * Λ) 4 19 =
      A_loc z 2 1 0 * Λ 2 19 + A_loc z 2 1 1 * Λ 4 19 + A_loc z 2 1 2 * Λ 11 19 +
      A_loc z 2 1 3 * Λ 12 19 + A_loc z 2 1 4 * Λ 19 19 + A_loc z 2 1 5 * Λ 25 19 +
      A_loc z 2 1 6 * Λ 29 19 + A_loc z 2 1 7 * Λ 34 19 + A_loc z 2 1 8 * Λ 39 19 +
      A_loc z 2 1 9 * Λ 44 19 := embed_row4_sum (A_loc z) (fun m => Λ m 19)
  rw [h1, h2, h3, Lam_2_19, Lam_4_19, Lam_11_19, Lam_12_19, Lam_19_19, Lam_25_19, Lam_29_19, Lam_34_19, Lam_39_19, Lam_44_19]
  ring

theorem LA_4_25 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 4 25 = A_loc z 2 1 5 - A_loc z 2 6 5 + (1 : ℝ) * A_loc z 2 1 0 + (1 : ℝ) * A_loc z 2 1 5 := by
  rw [Matrix.add_apply, Lambda_mul_row4, A48_eq_embed]
  have h1 : embed (A_loc z) 4 25 = A_loc z 2 1 5 := (embed_row4_ite (A_loc z) 25).trans rfl
  have h2 : embed (A_loc z) 29 25 = A_loc z 2 6 5 := (embed_row29_ite (A_loc z) 25).trans rfl
  have h3 : (embed (A_loc z) * Λ) 4 25 =
      A_loc z 2 1 0 * Λ 2 25 + A_loc z 2 1 1 * Λ 4 25 + A_loc z 2 1 2 * Λ 11 25 +
      A_loc z 2 1 3 * Λ 12 25 + A_loc z 2 1 4 * Λ 19 25 + A_loc z 2 1 5 * Λ 25 25 +
      A_loc z 2 1 6 * Λ 29 25 + A_loc z 2 1 7 * Λ 34 25 + A_loc z 2 1 8 * Λ 39 25 +
      A_loc z 2 1 9 * Λ 44 25 := embed_row4_sum (A_loc z) (fun m => Λ m 25)
  rw [h1, h2, h3, Lam_2_25, Lam_4_25, Lam_11_25, Lam_12_25, Lam_19_25, Lam_25_25, Lam_29_25, Lam_34_25, Lam_39_25, Lam_44_25]
  ring

theorem LA_4_29 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 4 29 = A_loc z 2 1 6 - A_loc z 2 6 6 + (-1 : ℝ) * A_loc z 2 1 1 + (1 : ℝ) * A_loc z 2 1 6 := by
  rw [Matrix.add_apply, Lambda_mul_row4, A48_eq_embed]
  have h1 : embed (A_loc z) 4 29 = A_loc z 2 1 6 := (embed_row4_ite (A_loc z) 29).trans rfl
  have h2 : embed (A_loc z) 29 29 = A_loc z 2 6 6 := (embed_row29_ite (A_loc z) 29).trans rfl
  have h3 : (embed (A_loc z) * Λ) 4 29 =
      A_loc z 2 1 0 * Λ 2 29 + A_loc z 2 1 1 * Λ 4 29 + A_loc z 2 1 2 * Λ 11 29 +
      A_loc z 2 1 3 * Λ 12 29 + A_loc z 2 1 4 * Λ 19 29 + A_loc z 2 1 5 * Λ 25 29 +
      A_loc z 2 1 6 * Λ 29 29 + A_loc z 2 1 7 * Λ 34 29 + A_loc z 2 1 8 * Λ 39 29 +
      A_loc z 2 1 9 * Λ 44 29 := embed_row4_sum (A_loc z) (fun m => Λ m 29)
  rw [h1, h2, h3, Lam_2_29, Lam_4_29, Lam_11_29, Lam_12_29, Lam_19_29, Lam_25_29, Lam_29_29, Lam_34_29, Lam_39_29, Lam_44_29]
  ring

theorem LA_4_34 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 4 34 = A_loc z 2 1 7 - A_loc z 2 6 7 + (1 / 2 : ℝ) * A_loc z 2 1 2 + (1 / 2 : ℝ) * A_loc z 2 1 4 + (3 / 2 : ℝ) * A_loc z 2 1 7 + (-1 / 2 : ℝ) * A_loc z 2 1 9 := by
  rw [Matrix.add_apply, Lambda_mul_row4, A48_eq_embed]
  have h1 : embed (A_loc z) 4 34 = A_loc z 2 1 7 := (embed_row4_ite (A_loc z) 34).trans rfl
  have h2 : embed (A_loc z) 29 34 = A_loc z 2 6 7 := (embed_row29_ite (A_loc z) 34).trans rfl
  have h3 : (embed (A_loc z) * Λ) 4 34 =
      A_loc z 2 1 0 * Λ 2 34 + A_loc z 2 1 1 * Λ 4 34 + A_loc z 2 1 2 * Λ 11 34 +
      A_loc z 2 1 3 * Λ 12 34 + A_loc z 2 1 4 * Λ 19 34 + A_loc z 2 1 5 * Λ 25 34 +
      A_loc z 2 1 6 * Λ 29 34 + A_loc z 2 1 7 * Λ 34 34 + A_loc z 2 1 8 * Λ 39 34 +
      A_loc z 2 1 9 * Λ 44 34 := embed_row4_sum (A_loc z) (fun m => Λ m 34)
  rw [h1, h2, h3, Lam_2_34, Lam_4_34, Lam_11_34, Lam_12_34, Lam_19_34, Lam_25_34, Lam_29_34, Lam_34_34, Lam_39_34, Lam_44_34]
  ring

theorem LA_4_39 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 4 39 = A_loc z 2 1 8 - A_loc z 2 6 8 + (1 : ℝ) * A_loc z 2 1 8 := by
  rw [Matrix.add_apply, Lambda_mul_row4, A48_eq_embed]
  have h1 : embed (A_loc z) 4 39 = A_loc z 2 1 8 := (embed_row4_ite (A_loc z) 39).trans rfl
  have h2 : embed (A_loc z) 29 39 = A_loc z 2 6 8 := (embed_row29_ite (A_loc z) 39).trans rfl
  have h3 : (embed (A_loc z) * Λ) 4 39 =
      A_loc z 2 1 0 * Λ 2 39 + A_loc z 2 1 1 * Λ 4 39 + A_loc z 2 1 2 * Λ 11 39 +
      A_loc z 2 1 3 * Λ 12 39 + A_loc z 2 1 4 * Λ 19 39 + A_loc z 2 1 5 * Λ 25 39 +
      A_loc z 2 1 6 * Λ 29 39 + A_loc z 2 1 7 * Λ 34 39 + A_loc z 2 1 8 * Λ 39 39 +
      A_loc z 2 1 9 * Λ 44 39 := embed_row4_sum (A_loc z) (fun m => Λ m 39)
  rw [h1, h2, h3, Lam_2_39, Lam_4_39, Lam_11_39, Lam_12_39, Lam_19_39, Lam_25_39, Lam_29_39, Lam_34_39, Lam_39_39, Lam_44_39]
  ring

theorem LA_4_44 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 4 44 = A_loc z 2 1 9 - A_loc z 2 6 9 + (-1 / 2 : ℝ) * A_loc z 2 1 2 + (-1 / 2 : ℝ) * A_loc z 2 1 4 + (-1 / 2 : ℝ) * A_loc z 2 1 7 + (3 / 2 : ℝ) * A_loc z 2 1 9 := by
  rw [Matrix.add_apply, Lambda_mul_row4, A48_eq_embed]
  have h1 : embed (A_loc z) 4 44 = A_loc z 2 1 9 := (embed_row4_ite (A_loc z) 44).trans rfl
  have h2 : embed (A_loc z) 29 44 = A_loc z 2 6 9 := (embed_row29_ite (A_loc z) 44).trans rfl
  have h3 : (embed (A_loc z) * Λ) 4 44 =
      A_loc z 2 1 0 * Λ 2 44 + A_loc z 2 1 1 * Λ 4 44 + A_loc z 2 1 2 * Λ 11 44 +
      A_loc z 2 1 3 * Λ 12 44 + A_loc z 2 1 4 * Λ 19 44 + A_loc z 2 1 5 * Λ 25 44 +
      A_loc z 2 1 6 * Λ 29 44 + A_loc z 2 1 7 * Λ 34 44 + A_loc z 2 1 8 * Λ 39 44 +
      A_loc z 2 1 9 * Λ 44 44 := embed_row4_sum (A_loc z) (fun m => Λ m 44)
  rw [h1, h2, h3, Lam_2_44, Lam_4_44, Lam_11_44, Lam_12_44, Lam_19_44, Lam_25_44, Lam_29_44, Lam_34_44, Lam_39_44, Lam_44_44]
  ring

theorem LA_28_1 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 28 1 = A_loc z 1 1 0 + A_loc z 1 6 0 + (1 : ℝ) * A_loc z 1 6 0 + (-1 : ℝ) * A_loc z 1 6 5 := by
  rw [Matrix.add_apply, Lambda_mul_row28, A48_eq_embed]
  have h1 : embed (A_loc z) 5 1 = A_loc z 1 1 0 := (embed_row5_ite (A_loc z) 1).trans rfl
  have h2 : embed (A_loc z) 28 1 = A_loc z 1 6 0 := (embed_row28_ite (A_loc z) 1).trans rfl
  have h3 : (embed (A_loc z) * Λ) 28 1 =
      A_loc z 1 6 0 * Λ 1 1 + A_loc z 1 6 1 * Λ 5 1 + A_loc z 1 6 2 * Λ 10 1 +
      A_loc z 1 6 3 * Λ 15 1 + A_loc z 1 6 4 * Λ 20 1 + A_loc z 1 6 5 * Λ 26 1 +
      A_loc z 1 6 6 * Λ 28 1 + A_loc z 1 6 7 * Λ 35 1 + A_loc z 1 6 8 * Λ 36 1 +
      A_loc z 1 6 9 * Λ 43 1 := embed_row28_sum (A_loc z) (fun m => Λ m 1)
  rw [h1, h2, h3, Lam_1_1, Lam_5_1, Lam_10_1, Lam_15_1, Lam_20_1, Lam_26_1, Lam_28_1, Lam_35_1, Lam_36_1, Lam_43_1]
  ring

theorem LA_28_5 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 28 5 = A_loc z 1 1 1 + A_loc z 1 6 1 + (1 : ℝ) * A_loc z 1 6 1 + (1 : ℝ) * A_loc z 1 6 6 := by
  rw [Matrix.add_apply, Lambda_mul_row28, A48_eq_embed]
  have h1 : embed (A_loc z) 5 5 = A_loc z 1 1 1 := (embed_row5_ite (A_loc z) 5).trans rfl
  have h2 : embed (A_loc z) 28 5 = A_loc z 1 6 1 := (embed_row28_ite (A_loc z) 5).trans rfl
  have h3 : (embed (A_loc z) * Λ) 28 5 =
      A_loc z 1 6 0 * Λ 1 5 + A_loc z 1 6 1 * Λ 5 5 + A_loc z 1 6 2 * Λ 10 5 +
      A_loc z 1 6 3 * Λ 15 5 + A_loc z 1 6 4 * Λ 20 5 + A_loc z 1 6 5 * Λ 26 5 +
      A_loc z 1 6 6 * Λ 28 5 + A_loc z 1 6 7 * Λ 35 5 + A_loc z 1 6 8 * Λ 36 5 +
      A_loc z 1 6 9 * Λ 43 5 := embed_row28_sum (A_loc z) (fun m => Λ m 5)
  rw [h1, h2, h3, Lam_1_5, Lam_5_5, Lam_10_5, Lam_15_5, Lam_20_5, Lam_26_5, Lam_28_5, Lam_35_5, Lam_36_5, Lam_43_5]
  ring

theorem LA_28_10 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 28 10 = A_loc z 1 1 2 + A_loc z 1 6 2 + (3 / 2 : ℝ) * A_loc z 1 6 2 + (-1 / 2 : ℝ) * A_loc z 1 6 4 + (-1 / 2 : ℝ) * A_loc z 1 6 7 + (-1 / 2 : ℝ) * A_loc z 1 6 9 := by
  rw [Matrix.add_apply, Lambda_mul_row28, A48_eq_embed]
  have h1 : embed (A_loc z) 5 10 = A_loc z 1 1 2 := (embed_row5_ite (A_loc z) 10).trans rfl
  have h2 : embed (A_loc z) 28 10 = A_loc z 1 6 2 := (embed_row28_ite (A_loc z) 10).trans rfl
  have h3 : (embed (A_loc z) * Λ) 28 10 =
      A_loc z 1 6 0 * Λ 1 10 + A_loc z 1 6 1 * Λ 5 10 + A_loc z 1 6 2 * Λ 10 10 +
      A_loc z 1 6 3 * Λ 15 10 + A_loc z 1 6 4 * Λ 20 10 + A_loc z 1 6 5 * Λ 26 10 +
      A_loc z 1 6 6 * Λ 28 10 + A_loc z 1 6 7 * Λ 35 10 + A_loc z 1 6 8 * Λ 36 10 +
      A_loc z 1 6 9 * Λ 43 10 := embed_row28_sum (A_loc z) (fun m => Λ m 10)
  rw [h1, h2, h3, Lam_1_10, Lam_5_10, Lam_10_10, Lam_15_10, Lam_20_10, Lam_26_10, Lam_28_10, Lam_35_10, Lam_36_10, Lam_43_10]
  ring

theorem LA_28_15 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 28 15 = A_loc z 1 1 3 + A_loc z 1 6 3 + (1 : ℝ) * A_loc z 1 6 3 := by
  rw [Matrix.add_apply, Lambda_mul_row28, A48_eq_embed]
  have h1 : embed (A_loc z) 5 15 = A_loc z 1 1 3 := (embed_row5_ite (A_loc z) 15).trans rfl
  have h2 : embed (A_loc z) 28 15 = A_loc z 1 6 3 := (embed_row28_ite (A_loc z) 15).trans rfl
  have h3 : (embed (A_loc z) * Λ) 28 15 =
      A_loc z 1 6 0 * Λ 1 15 + A_loc z 1 6 1 * Λ 5 15 + A_loc z 1 6 2 * Λ 10 15 +
      A_loc z 1 6 3 * Λ 15 15 + A_loc z 1 6 4 * Λ 20 15 + A_loc z 1 6 5 * Λ 26 15 +
      A_loc z 1 6 6 * Λ 28 15 + A_loc z 1 6 7 * Λ 35 15 + A_loc z 1 6 8 * Λ 36 15 +
      A_loc z 1 6 9 * Λ 43 15 := embed_row28_sum (A_loc z) (fun m => Λ m 15)
  rw [h1, h2, h3, Lam_1_15, Lam_5_15, Lam_10_15, Lam_15_15, Lam_20_15, Lam_26_15, Lam_28_15, Lam_35_15, Lam_36_15, Lam_43_15]
  ring

theorem LA_28_20 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 28 20 = A_loc z 1 1 4 + A_loc z 1 6 4 + (-1 / 2 : ℝ) * A_loc z 1 6 2 + (3 / 2 : ℝ) * A_loc z 1 6 4 + (1 / 2 : ℝ) * A_loc z 1 6 7 + (1 / 2 : ℝ) * A_loc z 1 6 9 := by
  rw [Matrix.add_apply, Lambda_mul_row28, A48_eq_embed]
  have h1 : embed (A_loc z) 5 20 = A_loc z 1 1 4 := (embed_row5_ite (A_loc z) 20).trans rfl
  have h2 : embed (A_loc z) 28 20 = A_loc z 1 6 4 := (embed_row28_ite (A_loc z) 20).trans rfl
  have h3 : (embed (A_loc z) * Λ) 28 20 =
      A_loc z 1 6 0 * Λ 1 20 + A_loc z 1 6 1 * Λ 5 20 + A_loc z 1 6 2 * Λ 10 20 +
      A_loc z 1 6 3 * Λ 15 20 + A_loc z 1 6 4 * Λ 20 20 + A_loc z 1 6 5 * Λ 26 20 +
      A_loc z 1 6 6 * Λ 28 20 + A_loc z 1 6 7 * Λ 35 20 + A_loc z 1 6 8 * Λ 36 20 +
      A_loc z 1 6 9 * Λ 43 20 := embed_row28_sum (A_loc z) (fun m => Λ m 20)
  rw [h1, h2, h3, Lam_1_20, Lam_5_20, Lam_10_20, Lam_15_20, Lam_20_20, Lam_26_20, Lam_28_20, Lam_35_20, Lam_36_20, Lam_43_20]
  ring

theorem LA_28_26 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 28 26 = A_loc z 1 1 5 + A_loc z 1 6 5 + (-1 : ℝ) * A_loc z 1 6 0 + (1 : ℝ) * A_loc z 1 6 5 := by
  rw [Matrix.add_apply, Lambda_mul_row28, A48_eq_embed]
  have h1 : embed (A_loc z) 5 26 = A_loc z 1 1 5 := (embed_row5_ite (A_loc z) 26).trans rfl
  have h2 : embed (A_loc z) 28 26 = A_loc z 1 6 5 := (embed_row28_ite (A_loc z) 26).trans rfl
  have h3 : (embed (A_loc z) * Λ) 28 26 =
      A_loc z 1 6 0 * Λ 1 26 + A_loc z 1 6 1 * Λ 5 26 + A_loc z 1 6 2 * Λ 10 26 +
      A_loc z 1 6 3 * Λ 15 26 + A_loc z 1 6 4 * Λ 20 26 + A_loc z 1 6 5 * Λ 26 26 +
      A_loc z 1 6 6 * Λ 28 26 + A_loc z 1 6 7 * Λ 35 26 + A_loc z 1 6 8 * Λ 36 26 +
      A_loc z 1 6 9 * Λ 43 26 := embed_row28_sum (A_loc z) (fun m => Λ m 26)
  rw [h1, h2, h3, Lam_1_26, Lam_5_26, Lam_10_26, Lam_15_26, Lam_20_26, Lam_26_26, Lam_28_26, Lam_35_26, Lam_36_26, Lam_43_26]
  ring

theorem LA_28_28 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 28 28 = A_loc z 1 1 6 + A_loc z 1 6 6 + (1 : ℝ) * A_loc z 1 6 1 + (1 : ℝ) * A_loc z 1 6 6 := by
  rw [Matrix.add_apply, Lambda_mul_row28, A48_eq_embed]
  have h1 : embed (A_loc z) 5 28 = A_loc z 1 1 6 := (embed_row5_ite (A_loc z) 28).trans rfl
  have h2 : embed (A_loc z) 28 28 = A_loc z 1 6 6 := (embed_row28_ite (A_loc z) 28).trans rfl
  have h3 : (embed (A_loc z) * Λ) 28 28 =
      A_loc z 1 6 0 * Λ 1 28 + A_loc z 1 6 1 * Λ 5 28 + A_loc z 1 6 2 * Λ 10 28 +
      A_loc z 1 6 3 * Λ 15 28 + A_loc z 1 6 4 * Λ 20 28 + A_loc z 1 6 5 * Λ 26 28 +
      A_loc z 1 6 6 * Λ 28 28 + A_loc z 1 6 7 * Λ 35 28 + A_loc z 1 6 8 * Λ 36 28 +
      A_loc z 1 6 9 * Λ 43 28 := embed_row28_sum (A_loc z) (fun m => Λ m 28)
  rw [h1, h2, h3, Lam_1_28, Lam_5_28, Lam_10_28, Lam_15_28, Lam_20_28, Lam_26_28, Lam_28_28, Lam_35_28, Lam_36_28, Lam_43_28]
  ring

theorem LA_28_35 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 28 35 = A_loc z 1 1 7 + A_loc z 1 6 7 + (-1 / 2 : ℝ) * A_loc z 1 6 2 + (1 / 2 : ℝ) * A_loc z 1 6 4 + (3 / 2 : ℝ) * A_loc z 1 6 7 + (1 / 2 : ℝ) * A_loc z 1 6 9 := by
  rw [Matrix.add_apply, Lambda_mul_row28, A48_eq_embed]
  have h1 : embed (A_loc z) 5 35 = A_loc z 1 1 7 := (embed_row5_ite (A_loc z) 35).trans rfl
  have h2 : embed (A_loc z) 28 35 = A_loc z 1 6 7 := (embed_row28_ite (A_loc z) 35).trans rfl
  have h3 : (embed (A_loc z) * Λ) 28 35 =
      A_loc z 1 6 0 * Λ 1 35 + A_loc z 1 6 1 * Λ 5 35 + A_loc z 1 6 2 * Λ 10 35 +
      A_loc z 1 6 3 * Λ 15 35 + A_loc z 1 6 4 * Λ 20 35 + A_loc z 1 6 5 * Λ 26 35 +
      A_loc z 1 6 6 * Λ 28 35 + A_loc z 1 6 7 * Λ 35 35 + A_loc z 1 6 8 * Λ 36 35 +
      A_loc z 1 6 9 * Λ 43 35 := embed_row28_sum (A_loc z) (fun m => Λ m 35)
  rw [h1, h2, h3, Lam_1_35, Lam_5_35, Lam_10_35, Lam_15_35, Lam_20_35, Lam_26_35, Lam_28_35, Lam_35_35, Lam_36_35, Lam_43_35]
  ring

theorem LA_28_36 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 28 36 = A_loc z 1 1 8 + A_loc z 1 6 8 + (1 : ℝ) * A_loc z 1 6 8 := by
  rw [Matrix.add_apply, Lambda_mul_row28, A48_eq_embed]
  have h1 : embed (A_loc z) 5 36 = A_loc z 1 1 8 := (embed_row5_ite (A_loc z) 36).trans rfl
  have h2 : embed (A_loc z) 28 36 = A_loc z 1 6 8 := (embed_row28_ite (A_loc z) 36).trans rfl
  have h3 : (embed (A_loc z) * Λ) 28 36 =
      A_loc z 1 6 0 * Λ 1 36 + A_loc z 1 6 1 * Λ 5 36 + A_loc z 1 6 2 * Λ 10 36 +
      A_loc z 1 6 3 * Λ 15 36 + A_loc z 1 6 4 * Λ 20 36 + A_loc z 1 6 5 * Λ 26 36 +
      A_loc z 1 6 6 * Λ 28 36 + A_loc z 1 6 7 * Λ 35 36 + A_loc z 1 6 8 * Λ 36 36 +
      A_loc z 1 6 9 * Λ 43 36 := embed_row28_sum (A_loc z) (fun m => Λ m 36)
  rw [h1, h2, h3, Lam_1_36, Lam_5_36, Lam_10_36, Lam_15_36, Lam_20_36, Lam_26_36, Lam_28_36, Lam_35_36, Lam_36_36, Lam_43_36]
  ring

theorem LA_28_43 (z : ℝ) :
    (Λ * A48 z + A48 z * Λ) 28 43 = A_loc z 1 1 9 + A_loc z 1 6 9 + (-1 / 2 : ℝ) * A_loc z 1 6 2 + (1 / 2 : ℝ) * A_loc z 1 6 4 + (1 / 2 : ℝ) * A_loc z 1 6 7 + (3 / 2 : ℝ) * A_loc z 1 6 9 := by
  rw [Matrix.add_apply, Lambda_mul_row28, A48_eq_embed]
  have h1 : embed (A_loc z) 5 43 = A_loc z 1 1 9 := (embed_row5_ite (A_loc z) 43).trans rfl
  have h2 : embed (A_loc z) 28 43 = A_loc z 1 6 9 := (embed_row28_ite (A_loc z) 43).trans rfl
  have h3 : (embed (A_loc z) * Λ) 28 43 =
      A_loc z 1 6 0 * Λ 1 43 + A_loc z 1 6 1 * Λ 5 43 + A_loc z 1 6 2 * Λ 10 43 +
      A_loc z 1 6 3 * Λ 15 43 + A_loc z 1 6 4 * Λ 20 43 + A_loc z 1 6 5 * Λ 26 43 +
      A_loc z 1 6 6 * Λ 28 43 + A_loc z 1 6 7 * Λ 35 43 + A_loc z 1 6 8 * Λ 36 43 +
      A_loc z 1 6 9 * Λ 43 43 := embed_row28_sum (A_loc z) (fun m => Λ m 43)
  rw [h1, h2, h3, Lam_1_43, Lam_5_43, Lam_10_43, Lam_15_43, Lam_20_43, Lam_26_43, Lam_28_43, Lam_35_43, Lam_36_43, Lam_43_43]
  ring


theorem IMcL_eq :
    Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L) =
      CPhysOutputHermitianSymmetries134.lift (G * L) +
        Complex.I • CPhysOutputHermitianSymmetries134.lift L := by
  have hGc : Gc = CPhysOutputHermitianSymmetries134.lift G := rfl
  rw [hGc, sub_mul, one_mul, Matrix.smul_mul, ← CPhysOutputHermitianSymmetries134.lift_mul,
    smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]

@[simp] theorem lift_re (R : Mat24) (r c : Fin 24) :
    (CPhysOutputHermitianSymmetries134.lift R r c).re = R r c := by
  simp [CPhysOutputHermitianSymmetries134.lift]

@[simp] theorem lift_im (R : Mat24) (r c : Fin 24) :
    (CPhysOutputHermitianSymmetries134.lift R r c).im = 0 := by
  simp [CPhysOutputHermitianSymmetries134.lift]

theorem rho_lift_rr (R : Mat24) (r c : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift R) (Fin.castAdd 24 r) (Fin.castAdd 24 c) = R r c := by
  unfold rho
  simp only [Fin.addCases_left, Fin.addCases_right, lift_re, lift_im, neg_zero]

theorem rho_lift_ri (R : Mat24) (r c : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift R) (Fin.castAdd 24 r) (Fin.natAdd 24 c) = 0 := by
  unfold rho
  simp only [Fin.addCases_left, Fin.addCases_right, lift_re, lift_im, neg_zero]

theorem rho_lift_ir (R : Mat24) (r c : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift R) (Fin.natAdd 24 r) (Fin.castAdd 24 c) = 0 := by
  unfold rho
  simp only [Fin.addCases_left, Fin.addCases_right, lift_re, lift_im, neg_zero]

theorem rho_lift_ii (R : Mat24) (r c : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift R) (Fin.natAdd 24 r) (Fin.natAdd 24 c) = R r c := by
  unfold rho
  simp only [Fin.addCases_left, Fin.addCases_right, lift_re, lift_im, neg_zero]

theorem rho_IMcL_rr (r c : Fin 24) :
    rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L))
      (Fin.castAdd 24 r) (Fin.castAdd 24 c) = (G * L) r c := by
  rw [IMcL_eq]
  unfold rho
  simp only [Fin.addCases_left, Fin.addCases_right, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    lift_re, lift_im]
  ring

theorem rho_IMcL_ri (r c : Fin 24) :
    rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L))
      (Fin.castAdd 24 r) (Fin.natAdd 24 c) = -L r c := by
  rw [IMcL_eq]
  unfold rho
  simp only [Fin.addCases_left, Fin.addCases_right, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    lift_re, lift_im]
  ring

theorem rho_IMcL_ir (r c : Fin 24) :
    rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L))
      (Fin.natAdd 24 r) (Fin.castAdd 24 c) = L r c := by
  rw [IMcL_eq]
  unfold rho
  simp only [Fin.addCases_left, Fin.addCases_right, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    lift_re, lift_im]
  ring

theorem rho_IMcL_ii (r c : Fin 24) :
    rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L))
      (Fin.natAdd 24 r) (Fin.natAdd 24 c) = (G * L) r c := by
  rw [IMcL_eq]
  unfold rho
  simp only [Fin.addCases_left, Fin.addCases_right, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    lift_re, lift_im]
  ring

theorem rho_L_sq_rr (r c : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L)
      (Fin.castAdd 24 r) (Fin.castAdd 24 c) = kr 1 adT2_lit r c := by
  rw [← CPhysOutputHermitianSymmetries134.lift_mul, L_mul_L, rho_lift_rr]

theorem rho_L_sq_ri (r c : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L)
      (Fin.castAdd 24 r) (Fin.natAdd 24 c) = 0 := by
  rw [← CPhysOutputHermitianSymmetries134.lift_mul, rho_lift_ri]

theorem rho_L_sq_ir (r c : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L)
      (Fin.natAdd 24 r) (Fin.castAdd 24 c) = 0 := by
  rw [← CPhysOutputHermitianSymmetries134.lift_mul, rho_lift_ir]

theorem rho_L_sq_ii (r c : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L)
      (Fin.natAdd 24 r) (Fin.natAdd 24 c) = kr 1 adT2_lit r c := by
  rw [← CPhysOutputHermitianSymmetries134.lift_mul, L_mul_L, rho_lift_ii]

theorem rho_IMcL_rr_row4 (c : Fin 24) :
    rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L))
      (Fin.castAdd 24 4) (Fin.castAdd 24 c) = if c = 4 then -1 else 0 := by
  rw [rho_IMcL_rr, G_mul_L, Matrix.add_apply, kr_j_row4, zero_add, L2_row4]

theorem rho_IMcL_ri_row4 (c : Fin 24) :
    rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L))
      (Fin.castAdd 24 4) (Fin.natAdd 24 c) = -(if c = 5 then -1 else 0) := by
  rw [rho_IMcL_ri]
  change -kr 1 adT 4 c = _
  rw [L_row4]

theorem rho_IMcL_ir_row4 (c : Fin 24) :
    rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L))
      (Fin.natAdd 24 4) (Fin.castAdd 24 c) = if c = 5 then -1 else 0 := by
  rw [rho_IMcL_ir]
  change kr 1 adT 4 c = _
  rw [L_row4]

theorem rho_IMcL_ii_row4 (c : Fin 24) :
    rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L))
      (Fin.natAdd 24 4) (Fin.natAdd 24 c) = if c = 4 then -1 else 0 := by
  rw [rho_IMcL_ii, G_mul_L, Matrix.add_apply, kr_j_row4, zero_add, L2_row4]

theorem litN_row4 (h r : ℝ) (c : Fin 24) :
    ZPN209.litN h r 4 c = Z1R03216.z1tab_nn_row4 h r c := by
  rw [ZPN209.adapter_N, Z1R03216.z1_nn_row_4]
  rfl

noncomputable def P_op (z : ℝ) : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
  (9 * d z ^ 20) • rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) (b z))) +
  (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) •
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM + (2 : ℝ) • Λ + 1) +
  ((α / 4 - δ) * k z ^ 2 * d z ^ 20) • 1 +
  (48 * z ^ 2 * k z * d z ^ 20) •
    rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) -
  (144 * z ^ 2 * b z ^ 2 * d z ^ 20) •
    rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L)

theorem Pc_decomp (z : ℝ) (i j : Fin (24 + 24)) :
    Pc z i j = P_op z i j +
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * A48 z i j +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * B48 z i j -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * (Λ * A48 z + A48 z * Λ) i j -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * (A48 z * A48 z) i j := by
  unfold Pc P_op
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

theorem P_op_row4_cast (z : ℝ) (c : Fin 24) :
    P_op z (Fin.castAdd 24 4) (Fin.castAdd 24 c) =
      (9 * d z ^ 20) * Z1R03216.z1tab_nn_row4 (2 * z) (b z) c +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) *
        (((if (4 : Fin 24) = c then 1 else 0) - (if c = 4 then -1 else 0)) +
          2 * (if (4 : Fin 24) = c then 1 else 0) +
          (if (Fin.castAdd 24 4 : Fin (24 + 24)) = Fin.castAdd 24 c then 1 else 0)) +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) *
        (if (Fin.castAdd 24 4 : Fin (24 + 24)) = Fin.castAdd 24 c then 1 else 0) +
      (48 * z ^ 2 * k z * d z ^ 20) * (if c = 4 then -1 else 0) -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * (if c = 4 then -1 else 0) := by
  unfold P_op
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    rho_lift_rr, litN_row4, mode_sq_rr_row4, lambda_rr_row4,
    rho_IMcL_rr_row4, rho_L_sq_rr, L2_row4, Matrix.one_apply]

theorem P_op_row4_nat (z : ℝ) (c : Fin 24) :
    P_op z (Fin.castAdd 24 4) (Fin.natAdd 24 c) =
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) *
        (2 * (if c = 5 then -1 else 0) +
          2 * (if c = 5 then -1 else 0) +
          (if (Fin.castAdd 24 4 : Fin (24 + 24)) = Fin.natAdd 24 c then 1 else 0)) +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) *
        (if (Fin.castAdd 24 4 : Fin (24 + 24)) = Fin.natAdd 24 c then 1 else 0) +
      (48 * z ^ 2 * k z * d z ^ 20) * (-(if c = 5 then -1 else 0)) := by
  unfold P_op
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    rho_lift_ri, mode_sq_ri_row4, lambda_ri_row4,
    rho_IMcL_ri_row4, rho_L_sq_ri, Matrix.one_apply, mul_zero, zero_add, sub_zero]

theorem P_op_row28_cast (z : ℝ) (c : Fin 24) :
    P_op z (Fin.natAdd 24 4) (Fin.castAdd 24 c) =
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) *
        (-(2 * (if c = 5 then -1 else 0)) +
          2 * (if c = 5 then 1 else 0) +
          (if (Fin.natAdd 24 4 : Fin (24 + 24)) = Fin.castAdd 24 c then 1 else 0)) +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) *
        (if (Fin.natAdd 24 4 : Fin (24 + 24)) = Fin.castAdd 24 c then 1 else 0) +
      (48 * z ^ 2 * k z * d z ^ 20) * (if c = 5 then -1 else 0) := by
  unfold P_op
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    rho_lift_ir, mode_sq_ir_row4, lambda_ir_row4,
    rho_IMcL_ir_row4, rho_L_sq_ir, Matrix.one_apply, mul_zero, zero_add, sub_zero]

theorem P_op_row28_nat (z : ℝ) (c : Fin 24) :
    P_op z (Fin.natAdd 24 4) (Fin.natAdd 24 c) =
      (9 * d z ^ 20) * Z1R03216.z1tab_nn_row4 (2 * z) (b z) c +
      (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) *
        (((if (4 : Fin 24) = c then 1 else 0) - (if c = 4 then -1 else 0)) +
          2 * (if (4 : Fin 24) = c then 1 else 0) +
          (if (Fin.natAdd 24 4 : Fin (24 + 24)) = Fin.natAdd 24 c then 1 else 0)) +
      ((α / 4 - δ) * k z ^ 2 * d z ^ 20) *
        (if (Fin.natAdd 24 4 : Fin (24 + 24)) = Fin.natAdd 24 c then 1 else 0) +
      (48 * z ^ 2 * k z * d z ^ 20) * (if c = 4 then -1 else 0) -
      (144 * z ^ 2 * b z ^ 2 * d z ^ 20) * (if c = 4 then -1 else 0) := by
  unfold P_op
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    rho_lift_ii, litN_row4, mode_sq_ii_row4, lambda_ii_row4,
    rho_IMcL_ii_row4, rho_L_sq_ii, L2_row4, Matrix.one_apply]


theorem P_op_4_2 (z : ℝ) : P_op z 4 2 = (9 * d z ^ 20) * ((32 / 3 : ℝ) * (2 * z) ^ 4) := by
  change P_op z (Fin.castAdd 24 4) (Fin.castAdd 24 2) = _
  rw [P_op_row4_cast]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_4_4 (z : ℝ) : P_op z 4 4 = (9 * d z ^ 20) * (2 * b z ^ 4 + 8 * (2 * z) ^ 2 * b z ^ 2 + 16 * (2 * z) ^ 4) + (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 5 + ((α / 4 - δ) * k z ^ 2 * d z ^ 20) - (48 * z ^ 2 * k z * d z ^ 20) + (144 * z ^ 2 * b z ^ 2 * d z ^ 20) := by
  change P_op z (Fin.castAdd 24 4) (Fin.castAdd 24 4) = _
  rw [P_op_row4_cast]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_4_11 (z : ℝ) : P_op z 4 11 = (9 * d z ^ 20) * ((-32 / 3 : ℝ) * (2 * z) ^ 3 * b z) := by
  change P_op z (Fin.castAdd 24 4) (Fin.castAdd 24 11) = _
  rw [P_op_row4_cast]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_4_12 (z : ℝ) : P_op z 4 12 = (9 * d z ^ 20) * ((-16 / 3 : ℝ) * (2 * z) ^ 3 * b z) := by
  change P_op z (Fin.castAdd 24 4) (Fin.castAdd 24 12) = _
  rw [P_op_row4_cast]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_4_19 (z : ℝ) : P_op z 4 19 = 0 := by
  change P_op z (Fin.castAdd 24 4) (Fin.castAdd 24 19) = _
  rw [P_op_row4_cast]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_4_25 (z : ℝ) : P_op z 4 25 = 0 := by
  change P_op z (Fin.castAdd 24 4) (Fin.natAdd 24 1) = _
  rw [P_op_row4_nat]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_4_29 (z : ℝ) : P_op z 4 29 = (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * (-4) + (48 * z ^ 2 * k z * d z ^ 20) := by
  change P_op z (Fin.castAdd 24 4) (Fin.natAdd 24 5) = _
  rw [P_op_row4_nat]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_4_34 (z : ℝ) : P_op z 4 34 = 0 := by
  change P_op z (Fin.castAdd 24 4) (Fin.natAdd 24 10) = _
  rw [P_op_row4_nat]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_4_39 (z : ℝ) : P_op z 4 39 = 0 := by
  change P_op z (Fin.castAdd 24 4) (Fin.natAdd 24 15) = _
  rw [P_op_row4_nat]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_4_44 (z : ℝ) : P_op z 4 44 = 0 := by
  change P_op z (Fin.castAdd 24 4) (Fin.natAdd 24 20) = _
  rw [P_op_row4_nat]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_28_1 (z : ℝ) : P_op z 28 1 = 0 := by
  change P_op z (Fin.natAdd 24 4) (Fin.castAdd 24 1) = _
  rw [P_op_row28_cast]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_28_5 (z : ℝ) : P_op z 28 5 = (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 4 - (48 * z ^ 2 * k z * d z ^ 20) := by
  change P_op z (Fin.natAdd 24 4) (Fin.castAdd 24 5) = _
  rw [P_op_row28_cast]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_28_10 (z : ℝ) : P_op z 28 10 = 0 := by
  change P_op z (Fin.natAdd 24 4) (Fin.castAdd 24 10) = _
  rw [P_op_row28_cast]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_28_15 (z : ℝ) : P_op z 28 15 = 0 := by
  change P_op z (Fin.natAdd 24 4) (Fin.castAdd 24 15) = _
  rw [P_op_row28_cast]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_28_20 (z : ℝ) : P_op z 28 20 = 0 := by
  change P_op z (Fin.natAdd 24 4) (Fin.castAdd 24 20) = _
  rw [P_op_row28_cast]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_28_26 (z : ℝ) : P_op z 28 26 = (9 * d z ^ 20) * ((32 / 3 : ℝ) * (2 * z) ^ 4) := by
  change P_op z (Fin.natAdd 24 4) (Fin.natAdd 24 2) = _
  rw [P_op_row28_nat]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_28_28 (z : ℝ) : P_op z 28 28 = (9 * d z ^ 20) * (2 * b z ^ 4 + 8 * (2 * z) ^ 2 * b z ^ 2 + 16 * (2 * z) ^ 4) + (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) * 5 + ((α / 4 - δ) * k z ^ 2 * d z ^ 20) - (48 * z ^ 2 * k z * d z ^ 20) + (144 * z ^ 2 * b z ^ 2 * d z ^ 20) := by
  change P_op z (Fin.natAdd 24 4) (Fin.natAdd 24 4) = _
  rw [P_op_row28_nat]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_28_35 (z : ℝ) : P_op z 28 35 = (9 * d z ^ 20) * ((-32 / 3 : ℝ) * (2 * z) ^ 3 * b z) := by
  change P_op z (Fin.natAdd 24 4) (Fin.natAdd 24 11) = _
  rw [P_op_row28_nat]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_28_36 (z : ℝ) : P_op z 28 36 = (9 * d z ^ 20) * ((-16 / 3 : ℝ) * (2 * z) ^ 3 * b z) := by
  change P_op z (Fin.natAdd 24 4) (Fin.natAdd 24 12) = _
  rw [P_op_row28_nat]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring

theorem P_op_28_43 (z : ℝ) : P_op z 28 43 = 0 := by
  change P_op z (Fin.natAdd 24 4) (Fin.natAdd 24 19) = _
  rw [P_op_row28_nat]
  norm_num [Z1R03216.z1tab_nn_row4, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  try ring


end

end CPhysUnit557DenseRows04Polynomial275
