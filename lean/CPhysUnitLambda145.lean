import CPhysFrame007
import CPhysRealification140
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysUnitLambda145
open KWCPhys363 KWCPhysFrame007

theorem j_table : j = ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0]] := by
  ext i k
  fin_cases i <;> fin_cases k
  · change j 0 0 = 0
    exact KWCPhysFrame007.j_entry0_0
  · change j 0 1 = 0
    exact KWCPhysFrame007.j_entry0_1
  · change j 0 2 = 0
    exact KWCPhysFrame007.j_entry0_2
  · change j 0 3 = 0
    exact KWCPhysFrame007.j_entry0_3
  · change j 0 4 = 0
    exact KWCPhysFrame007.j_entry0_4
  · change j 0 5 = 0
    exact KWCPhysFrame007.j_entry0_5
  · change j 0 6 = 0
    exact KWCPhysFrame007.j_entry0_6
  · change j 0 7 = 0
    exact KWCPhysFrame007.j_entry0_7
  · change j 1 0 = 0
    exact KWCPhysFrame007.j_entry1_0
  · change j 1 1 = 0
    exact KWCPhysFrame007.j_entry1_1
  · change j 1 2 = 0
    exact KWCPhysFrame007.j_entry1_2
  · change j 1 3 = 0
    exact KWCPhysFrame007.j_entry1_3
  · change j 1 4 = 0
    exact KWCPhysFrame007.j_entry1_4
  · change j 1 5 = 0
    exact KWCPhysFrame007.j_entry1_5
  · change j 1 6 = 0
    exact KWCPhysFrame007.j_entry1_6
  · change j 1 7 = 0
    exact KWCPhysFrame007.j_entry1_7
  · change j 2 0 = 0
    exact KWCPhysFrame007.j_entry2_0
  · change j 2 1 = 0
    exact KWCPhysFrame007.j_entry2_1
  · change j 2 2 = 0
    exact KWCPhysFrame007.j_entry2_2
  · change j 2 3 = 0
    exact KWCPhysFrame007.j_entry2_3
  · change j 2 4 = 0
    exact KWCPhysFrame007.j_entry2_4
  · change j 2 5 = 0
    exact KWCPhysFrame007.j_entry2_5
  · change j 2 6 = 0
    exact KWCPhysFrame007.j_entry2_6
  · change j 2 7 = 1
    exact KWCPhysFrame007.j_entry2_7
  · change j 3 0 = 0
    exact KWCPhysFrame007.j_entry3_0
  · change j 3 1 = 0
    exact KWCPhysFrame007.j_entry3_1
  · change j 3 2 = 0
    exact KWCPhysFrame007.j_entry3_2
  · change j 3 3 = 0
    exact KWCPhysFrame007.j_entry3_3
  · change j 3 4 = 0
    exact KWCPhysFrame007.j_entry3_4
  · change j 3 5 = 0
    exact KWCPhysFrame007.j_entry3_5
  · change j 3 6 = -1
    exact KWCPhysFrame007.j_entry3_6
  · change j 3 7 = 0
    exact KWCPhysFrame007.j_entry3_7
  · change j 4 0 = 0
    exact KWCPhysFrame007.j_entry4_0
  · change j 4 1 = 0
    exact KWCPhysFrame007.j_entry4_1
  · change j 4 2 = 0
    exact KWCPhysFrame007.j_entry4_2
  · change j 4 3 = 0
    exact KWCPhysFrame007.j_entry4_3
  · change j 4 4 = 0
    exact KWCPhysFrame007.j_entry4_4
  · change j 4 5 = 0
    exact KWCPhysFrame007.j_entry4_5
  · change j 4 6 = 0
    exact KWCPhysFrame007.j_entry4_6
  · change j 4 7 = 0
    exact KWCPhysFrame007.j_entry4_7
  · change j 5 0 = 0
    exact KWCPhysFrame007.j_entry5_0
  · change j 5 1 = 0
    exact KWCPhysFrame007.j_entry5_1
  · change j 5 2 = 0
    exact KWCPhysFrame007.j_entry5_2
  · change j 5 3 = 0
    exact KWCPhysFrame007.j_entry5_3
  · change j 5 4 = 0
    exact KWCPhysFrame007.j_entry5_4
  · change j 5 5 = 0
    exact KWCPhysFrame007.j_entry5_5
  · change j 5 6 = 0
    exact KWCPhysFrame007.j_entry5_6
  · change j 5 7 = 0
    exact KWCPhysFrame007.j_entry5_7
  · change j 6 0 = 0
    exact KWCPhysFrame007.j_entry6_0
  · change j 6 1 = 0
    exact KWCPhysFrame007.j_entry6_1
  · change j 6 2 = 0
    exact KWCPhysFrame007.j_entry6_2
  · change j 6 3 = 1
    exact KWCPhysFrame007.j_entry6_3
  · change j 6 4 = 0
    exact KWCPhysFrame007.j_entry6_4
  · change j 6 5 = 0
    exact KWCPhysFrame007.j_entry6_5
  · change j 6 6 = 0
    exact KWCPhysFrame007.j_entry6_6
  · change j 6 7 = 0
    exact KWCPhysFrame007.j_entry6_7
  · change j 7 0 = 0
    exact KWCPhysFrame007.j_entry7_0
  · change j 7 1 = 0
    exact KWCPhysFrame007.j_entry7_1
  · change j 7 2 = -1
    exact KWCPhysFrame007.j_entry7_2
  · change j 7 3 = 0
    exact KWCPhysFrame007.j_entry7_3
  · change j 7 4 = 0
    exact KWCPhysFrame007.j_entry7_4
  · change j 7 5 = 0
    exact KWCPhysFrame007.j_entry7_5
  · change j 7 6 = 0
    exact KWCPhysFrame007.j_entry7_6
  · change j 7 7 = 0
    exact KWCPhysFrame007.j_entry7_7

theorem j_square : j * j = ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, -1]] := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, j_table]

theorem j_cube : j ^ 3 = -j := by
  rw [show j ^ 3 = (j * j) * j by noncomm_ring, j_square]
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, j_table]

theorem adT_cube : adT ^ 3 = -adT := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ, adT]


noncomputable def A : Mat24 := kr j 1

theorem A_cube : A ^ 3 = -A := by
  rw [show A ^ 3 = (A * A) * A by noncomm_ring]
  simp only [A, kr_mul, Matrix.mul_one]
  rw [show (j * j) * j = j ^ 3 by noncomm_ring, j_cube, kr_neg_left]

theorem L_cube : L ^ 3 = -L := by
  rw [show L ^ 3 = (L * L) * L by noncomm_ring]
  simp only [L, kr_mul, Matrix.one_mul]
  rw [show (adT * adT) * adT = adT ^ 3 by noncomm_ring, adT_cube, kr_neg_right]

theorem A_L_commute : Commute A L := by
  show A * L = L * A
  simp only [A, L, kr_mul, Matrix.mul_one, Matrix.one_mul]

theorem fourth_fifth (a : Mat24) (hc : a ^ 3 = -a) :
    a ^ 4 = -(a ^ 2) ∧ a ^ 5 = a := by
  constructor
  · rw [show a ^ 4 = a ^ 3 * a by noncomm_ring, hc, neg_mul, ← pow_two]
  · rw [show a ^ 5 = a ^ 2 * a ^ 3 by noncomm_ring, hc, mul_neg,
      ← pow_succ, hc, neg_neg]

theorem matrix_nat24 (n : ℕ) : (n : Mat24) = (n : ℝ) • (1 : Mat24) := by
  simpa using (Algebra.algebraMap_eq_smul_one (R := ℝ) (A := Mat24) (n : ℝ))

theorem G_annihilator : G ^ 5 + (5 : ℝ) • G ^ 3 + (4 : ℝ) • G = 0 := by
  have h3 := A_L_commute.add_pow 3
  have h5 := A_L_commute.add_pow 5
  have ha := fourth_fifth A A_cube
  have hb := fourth_fifth L L_cube
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose, pow_zero, pow_one, matrix_nat24, Matrix.mul_smul, mul_one, one_mul] at h3 h5
  simp only [ha.1, ha.2, hb.1, hb.2, A_cube, L_cube, neg_mul, mul_neg,
    neg_neg, smul_neg] at h3 h5
  change (A + L) ^ 5 + (5 : ℝ) • (A + L) ^ 3 + (4 : ℝ) • (A + L) = 0
  rw [h3, h5]
  ext i k
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.zero_apply, smul_eq_mul]
  ring

abbrev Sum48 := Fin 24 ⊕ Fin 24
abbrev MatSum48 := Matrix Sum48 Sum48 ℝ
abbrev Mat48 := Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ
noncomputable def J48 : MatSum48 := Matrix.fromBlocks 0 G (-G) 0

theorem J48_square : J48 ^ 2 = Matrix.fromBlocks (-(G ^ 2)) 0 0 (-(G ^ 2)) := by
  simp [J48, pow_two, Matrix.fromBlocks_multiply]

theorem J48_cube : J48 ^ 3 = Matrix.fromBlocks 0 (-(G ^ 3)) (G ^ 3) 0 := by
  rw [show J48 ^ 3 = J48 ^ 2 * J48 by noncomm_ring, J48_square]
  simp [J48, Matrix.fromBlocks_multiply, pow_succ]

theorem J48_fifth : J48 ^ 5 = Matrix.fromBlocks 0 (G ^ 5) (-(G ^ 5)) 0 := by
  rw [show J48 ^ 5 = J48 ^ 3 * J48 ^ 2 by noncomm_ring, J48_cube, J48_square]
  simp only [Matrix.fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add,
    neg_mul, mul_neg, neg_neg]
  congr 1 <;> noncomm_ring

theorem J48_annihilator : J48 ^ 5 - (5 : ℝ) • J48 ^ 3 + (4 : ℝ) • J48 = 0 := by
  rw [J48_fifth, J48_cube]
  ext i k
  rcases i with i | i <;> rcases k with k | k <;>
    simp only [J48, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.zero_apply, smul_eq_mul]
  · ring
  · have h := congrFun (congrFun G_annihilator i) k
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h
    linarith
  · have h := congrFun (congrFun G_annihilator i) k
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h
    linarith
  · ring

noncomputable def ModeM : Mat48 := fun i j => Fin.addCases
        (fun r => Fin.addCases
          (fun q => if r = q then 1 else 0) (fun q => G r q) j)
        (fun r => Fin.addCases
          (fun q => -G r q) (fun q => if r = q then 1 else 0) j) i
noncomputable def Pi (m : Mat48) : Mat48 :=
  (1 / 24 : ℝ) • (m * (m - 1) * (m - (2 : ℝ) • 1) * (m - (3 : ℝ) • 1))
noncomputable def Lambda (m : Mat48) : Mat48 := m + (2 : ℝ) • Pi m

noncomputable def changeIndex : MatSum48 ≃ₐ[ℝ] Mat48 :=
  Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv

theorem ModeM_blocks : ModeM = changeIndex (J48 + 1) := by
  ext i k
  obtain ⟨i, rfl⟩ := (finSumFinEquiv : Sum48 ≃ Fin (24 + 24)).surjective i
  obtain ⟨k, rfl⟩ := (finSumFinEquiv : Sum48 ≃ Fin (24 + 24)).surjective k
  simp only [changeIndex, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases k with k | k <;>
    simp only [changeIndex, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, ModeM,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.addCases_left,
      Fin.addCases_right, J48, Matrix.fromBlocks, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Matrix.add_apply, Matrix.zero_apply,
      Matrix.neg_apply] <;> simp [Matrix.one_apply]

theorem ModeM_symmetric : ModeM.transpose = ModeM := by
  rw [ModeM_blocks]
  have h : (J48 + 1).transpose = J48 + 1 := by
    simp [J48, Matrix.transpose_add, Matrix.fromBlocks_transpose, G_skew]
  change ((J48 + 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).transpose =
    (J48 + 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  rw [Matrix.transpose_submatrix, h]

theorem ModeM_shift_annihilator :
    (ModeM - 1) ^ 5 - (5 : ℝ) • (ModeM - 1) ^ 3 + (4 : ℝ) • (ModeM - 1) = 0 := by
  have h := congrArg changeIndex J48_annihilator
  rw [ModeM_blocks]
  simpa only [map_add, map_one, add_sub_cancel_right, map_sub, map_pow,
    map_smul, map_zero] using h

open Polynomial
noncomputable def tPoly : Polynomial ℝ := Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 3)
noncomputable def hPoly : Polynomial ℝ := (Polynomial.X + 1) * tPoly

theorem shift_polynomial : hPoly = (Polynomial.X - 1) ^ 5 - Polynomial.C 5 * (Polynomial.X - 1) ^ 3 + Polynomial.C 4 * (Polynomial.X - 1) := by
  unfold hPoly tPoly
  norm_num only [map_ofNat]
  ring

theorem t_polynomial : tPoly = Polynomial.X ^ 4 - Polynomial.C 6 * Polynomial.X ^ 3 + Polynomial.C 11 * Polynomial.X ^ 2 - Polynomial.C 6 * Polynomial.X := by
  unfold tPoly
  norm_num only [map_ofNat]
  ring

theorem square_polynomial :
    (Polynomial.C 12 * Polynomial.X + tPoly) ^ 2 - (Polynomial.C 12 * Polynomial.X) ^ 2 =
      hPoly * (Polynomial.X ^ 3 - Polynomial.C 7 * Polynomial.X ^ 2 + Polynomial.C 18 * Polynomial.X) := by
  unfold hPoly tPoly
  norm_num only [map_ofNat]
  ring

theorem eval_t (m : Mat48) :
    aeval m tPoly = m * (m - 1) * (m - (2 : ℝ) • 1) * (m - (3 : ℝ) • 1) := by
  simp [tPoly, Algebra.algebraMap_eq_smul_one]

theorem eval_t_expanded (m : Mat48) :
    aeval m tPoly = m ^ 4 - (6 : ℝ) • m ^ 3 + (11 : ℝ) • m ^ 2 - (6 : ℝ) • m := by
  rw [t_polynomial]
  simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul]

theorem eval_h : aeval ModeM hPoly = 0 := by
  rw [shift_polynomial]
  simpa [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul] using ModeM_shift_annihilator

theorem Lambda_symmetric : (Lambda ModeM).transpose = Lambda ModeM := by
  have ht : (aeval ModeM tPoly).transpose = aeval ModeM tPoly := by
    rw [eval_t_expanded]
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_pow, ModeM_symmetric]
  dsimp [Lambda, Pi]
  rw [← eval_t]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, ModeM_symmetric, ht]

theorem Lambda_square : Lambda ModeM * Lambda ModeM = ModeM * ModeM := by
  have h := congrArg (aeval ModeM) square_polynomial
  have hh :
      ((12 : ℝ) • ModeM + aeval ModeM tPoly) *
        ((12 : ℝ) • ModeM + aeval ModeM tPoly) -
      ((12 : ℝ) • ModeM) * ((12 : ℝ) • ModeM) = 0 := by
    simpa [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, pow_two, eval_h] using h
  apply sub_eq_zero.mp
  calc
    Lambda ModeM * Lambda ModeM - ModeM * ModeM =
      (1 / 144 : ℝ) •
        (((12 : ℝ) • ModeM + aeval ModeM tPoly) *
          ((12 : ℝ) • ModeM + aeval ModeM tPoly) -
          ((12 : ℝ) • ModeM) * ((12 : ℝ) • ModeM)) := by
      rw [eval_t]
      dsimp [Lambda, Pi]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_add, smul_sub]
      ext i k
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    _ = 0 := by rw [hh, smul_zero]

theorem literal_lambda_algebra :
    let ModeM : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      fun i j => Fin.addCases
        (fun r => Fin.addCases
          (fun q => if r = q then 1 else 0) (fun q => G r q) j)
        (fun r => Fin.addCases
          (fun q => -G r q) (fun q => if r = q then 1 else 0) j) i
    let Pi : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      (1 / 24 : ℝ) •
        (ModeM * (ModeM - 1) * (ModeM - (2 : ℝ) • 1) *
          (ModeM - (3 : ℝ) • 1))
    let Lambda : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      ModeM + (2 : ℝ) • Pi
    Lambda.transpose = Lambda ∧ Lambda * Lambda = ModeM * ModeM := by
  change (Lambda ModeM).transpose = Lambda ModeM ∧
    Lambda ModeM * Lambda ModeM = ModeM * ModeM
  exact ⟨Lambda_symmetric, Lambda_square⟩
end CPhysUnitLambda145
