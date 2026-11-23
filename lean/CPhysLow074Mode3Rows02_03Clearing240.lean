import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows02_03Clearing240

noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT
noncomputable def T : Mat24 := Tx + Tt
noncomputable def C4 : Mat24 := T + T * T
noncomputable def C2 : Mat24 := (4 : ℝ) • Tx + (4 : ℝ) • (T * Tt + Tt * T)
noncomputable def C1 : Mat24 := (-(16 / 3 : ℝ)) • (Y * L) +
  (8 / 3 : ℝ) • (X * Tx) - (16 / 3 : ℝ) • (X * Tt) +
  (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))
noncomputable def C0 : Mat24 := (16 / 3 : ℝ) • Tt -
  (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)

theorem normal_form (h r : ℝ) :
    ZPN209.litN h r = r ^ 4 • C4 + (r ^ 2 * h ^ 2) • C2 +
      (r * h ^ 3) • C1 + h ^ 4 • C0 :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r

theorem chart_d_pos (z : ℝ) : 0 < 1 + z ^ 2 := by positivity
theorem chart_b_pos (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : 0 < 1 - z ^ 2 := by
  nlinarith
theorem chart_k_pos (z : ℝ) : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4 := by positivity
theorem chart_p (z : ℝ) :
    p (2 * z / (1 + z ^ 2)) = ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 := by
  unfold p
  field_simp [ne_of_gt (chart_d_pos z)]
  <;> ring
theorem chart_s (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    s (2 * z / (1 + z ^ 2)) = (1 - z ^ 2) / (1 + z ^ 2) := by
  unfold s
  rw [chart_p, Real.sqrt_sq (le_of_lt (div_pos (chart_b_pos z hz0 hz1) (chart_d_pos z)))]
theorem chart_q (z : ℝ) :
    q (2 * z / (1 + z ^ 2)) = (3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2) := by
  unfold q
  field_simp [ne_of_gt (chart_d_pos z)]
  <;> ring

theorem j_row_slot0 (k : Fin 8) : KWCPhys363.j 0 k = 0 := by
  fin_cases k <;>
    norm_num [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix,
      Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem j_row_slot1 (k : Fin 8) : KWCPhys363.j 1 k = 0 := by
  fin_cases k <;>
    norm_num [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix,
      Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem j_col_slot1 (k : Fin 8) : KWCPhys363.j k 1 = 0 := by
  fin_cases k <;>
    simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight]
theorem adT_row0 (m : Fin 3) : adT 0 m = 0 := by
  fin_cases m <;> simp [adT]
theorem adT_col0 (m : Fin 3) : adT m 0 = 0 := by
  fin_cases m <;> simp [adT]

noncomputable def mode3 (v : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (Complex.I * (3 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
    CPhysOutputHermitianSymmetries134.lift (G + v • L)
noncomputable def Mn3 : Matrix (Fin 24) (Fin 24) ℂ :=
  (3 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
    Complex.I • CPhysOutputHermitianSymmetries134.lift G
noncomputable def resid (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) • ((mode3 (a h)).conjTranspose * mode3 (a h)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
    CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
  ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 +
  (2 : ℂ) • Mn3 - ((h ^ 2 / p h : ℝ) : ℂ) • (Mn3 * Mn3)

noncomputable def realify (A : Matrix (Fin 24) (Fin 24) ℂ) :
    Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
  Fin.addCases
    (fun a => Fin.addCases (fun b => (A a b).re) (fun b => -(A a b).im) c)
    (fun a => Fin.addCases (fun b => (A a b).im) (fun b => (A a b).re) c) r

noncomputable def lam (z : ℝ) : ℝ :=
  16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2

noncomputable def idxL : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]
noncomputable def tabL : Fin 8 → B557.Raw3 := ![B074.Q_n3g0, B074.Q_n3g1, B074.Q_n3g2, B074.Q_n3g3, B074.Q_n3g4, B074.Q_n3g5, B074.Q_n3g6, B074.Q_n3g7]
noncomputable def qmat (z : ℝ) : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
  ∑ b : Fin 8, if i.val ∈ idxL b ∧ j.val ∈ idxL b then
    B557.pev (B557.pget (tabL b) ((idxL b).idxOf i.val) ((idxL b).idxOf j.val)) z
  else 0


namespace R02


theorem L_row_R (k : Fin 24) : L 2 k = if k = 1 then (1 : ℝ) else 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_P (k : Fin 24) : L 1 k = if k = 2 then (-1 : ℝ) else 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row_R (k : Fin 24) : G 2 k = if k = 1 then (1 : ℝ) else 0 := by
  have h0 : KWCPhys363.j (slot 2) (slot k) = 0 := j_row_slot0 _
  simp [G, kr, h0, L_row_R]

theorem G_row_P (k : Fin 24) : G 1 k = if k = 2 then (-1 : ℝ) else 0 := by
  have h0 : KWCPhys363.j (slot 1) (slot k) = 0 := j_row_slot0 _
  simp [G, kr, h0, L_row_P]

theorem G_col_R (k : Fin 24) : G k 2 = if k = 1 then (-1 : ℝ) else 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.G_skew 2) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, G_row_R] at ht
  rw [ht]; split_ifs <;> norm_num

theorem L_col_R (k : Fin 24) : L k 2 = if k = 1 then (-1 : ℝ) else 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.L_skew 2) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, L_row_R] at ht
  rw [ht]; split_ifs <;> norm_num

theorem base_L_5 (k : Fin 24) : L 5 k = (if k = 4 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_15 (k : Fin 24) : L 15 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_20 (k : Fin 24) : L 20 k = (if k = 19 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_2 (k : Fin 24) : T 2 k = (if k = 4 then (1 : ℝ) else 0) + (if k = 21 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_4 (k : Fin 24) : T 4 k = (if k = 2 then (1 : ℝ) else 0) + (if k = 21 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_21 (k : Fin 24) : T 21 k = (if k = 2 then (-1 : ℝ) else 0) + (if k = 4 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_2 (k : Fin 24) : Tt 2 k = (if k = 4 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_4 (k : Fin 24) : Tt 4 k = (if k = 2 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_11 (k : Fin 24) : Tt 11 k = (if k = 19 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_21 (k : Fin 24) : Tt 21 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_2 (k : Fin 24) : Tx 2 k = (if k = 21 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_11 (k : Fin 24) : Tx 11 k = (if k = 12 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_19 (k : Fin 24) : Tx 19 k = (if k = 12 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_20 (k : Fin 24) : Tx 20 k = (if k = 15 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_2 (k : Fin 24) : X 2 k = (if k = 11 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_2 (k : Fin 24) : Y 2 k = (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_11 (k : Fin 24) : Y 11 k = (if k = 5 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 2 k = if k = 2 then 2 else 0 := by
  simp [C4, Matrix.mul_apply, base_L_5, base_L_15, base_L_20, base_T_2, base_T_4, base_T_21, base_Tt_2, base_Tt_4, base_Tt_11, base_Tt_21, base_Tx_2, base_Tx_11, base_Tx_19, base_Tx_20, base_X_2, base_Y_2, base_Y_11,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c2_row (k : Fin 24) : C2 2 k = if k = 2 then 8 else 0 := by
  simp [C2, Matrix.mul_apply, base_L_5, base_L_15, base_L_20, base_T_2, base_T_4, base_T_21, base_Tt_2, base_Tt_4, base_Tt_11, base_Tt_21, base_Tx_2, base_Tx_11, base_Tx_19, base_Tx_20, base_X_2, base_Y_2, base_Y_11,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c1_row (k : Fin 24) : C1 2 k =
    (if k = 12 then (16 / 3 : ℝ) else 0) + (if k = 19 then (32 / 3 : ℝ) else 0) := by
  simp [C1, Matrix.mul_apply, base_L_5, base_L_15, base_L_20, base_T_2, base_T_4, base_T_21, base_Tt_2, base_Tt_4, base_Tt_11, base_Tt_21, base_Tx_2, base_Tx_11, base_Tx_19, base_Tx_20, base_X_2, base_Y_2, base_Y_11,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c0_row (k : Fin 24) : C0 2 k =
    (if k = 2 then (16 : ℝ) else 0) + (if k = 4 then (32 / 3 : ℝ) else 0) := by
  simp [C0, Matrix.mul_apply, base_L_5, base_L_15, base_L_20, base_T_2, base_T_4, base_T_21, base_Tt_2, base_Tt_4, base_Tt_11, base_Tt_21, base_Tx_2, base_Tx_11, base_Tx_19, base_Tx_20, base_X_2, base_Y_2, base_Y_11,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem litN_row (h r : ℝ) (k : Fin 24) :
    ZPN209.litN h r 2 k =
      (r ^ 4 * 2 + r ^ 2 * h ^ 2 * 8 + h ^ 4 * 16) * (if k = 2 then (1 : ℝ) else 0) +
      (r * h ^ 3) * ((if k = 12 then (16 / 3 : ℝ) else 0) + (if k = 19 then (32 / 3 : ℝ) else 0)) +
      h ^ 4 * ((if k = 4 then (32 / 3 : ℝ) else 0)) := by
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    c4_row, c2_row, c1_row, c0_row]
  split_ifs <;> ring

theorem mode3_rowR (v : ℝ) (k : Fin 24) : mode3 v 2 k =
    (if k = 2 then Complex.I * 3 else 0) + (if k = 1 then (((1 + v) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 2 with rfl | h1
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R]
  rcases eq_or_ne k 1 with rfl | h2
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R]; try ring
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem mode3_rowP (v : ℝ) (k : Fin 24) : mode3 v 1 k =
    (if k = 1 then Complex.I * 3 else 0) + (if k = 2 then (((-(1 + v)) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 1 with rfl | h1
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P]
  rcases eq_or_ne k 2 with rfl | h2
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P]; try ring
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem mode3_colR (v : ℝ) (m : Fin 24) : mode3 v m 2 =
    (if m = 2 then Complex.I * 3 else 0) + (if m = 1 then (((-(1 + v)) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne m 2 with rfl | h1
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R]
  rcases eq_or_ne m 1 with rfl | h2
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R]; try ring
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R, h1, h2,
      Matrix.one_apply]

theorem Mn3_rowR (k : Fin 24) : Mn3 2 k =
    (if k = 2 then (3 : ℂ) else 0) + (if k = 1 then -Complex.I else 0) := by
  rcases eq_or_ne k 2 with rfl | h1
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_R]
  rcases eq_or_ne k 1 with rfl | h2
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_R]
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_R, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem Mn3_rowP (k : Fin 24) : Mn3 1 k =
    (if k = 1 then (3 : ℂ) else 0) + (if k = 2 then Complex.I else 0) := by
  rcases eq_or_ne k 1 with rfl | h1
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_P]
  rcases eq_or_ne k 2 with rfl | h2
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_P]
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_P, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem gram_rowR (v : ℝ) (k : Fin 24) :
    ((mode3 v).conjTranspose * mode3 v) 2 k =
      (if k = 2 then ((9 + (1 + v) ^ 2 : ℝ) : ℂ) else 0) +
      (if k = 1 then ((-6 * (1 + v) : ℝ) : ℂ) * Complex.I else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (2 : Fin 24) (1 : Fin 24) (by decide)]
  · simp only [Matrix.conjTranspose_apply, mode3_colR, mode3_rowR, mode3_rowP]
    rcases eq_or_ne k 2 with rfl | h1
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    rcases eq_or_ne k 1 with rfl | h2
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    · simp [h1, h2]
  · intro m hm
    simp [Matrix.conjTranspose_apply, mode3_colR, hm.1, hm.2]

theorem Mn3sq_rowR (k : Fin 24) : (Mn3 * Mn3) 2 k =
    (if k = 2 then (10 : ℂ) else 0) + (if k = 1 then -(6 * Complex.I) else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (2 : Fin 24) (1 : Fin 24) (by decide)]
  · simp only [Mn3_rowR, Mn3_rowP]
    rcases eq_or_ne k 2 with rfl | h1
    · simp; apply Complex.ext <;> simp <;> ring
    rcases eq_or_ne k 1 with rfl | h2
    · simp; try ring
    · simp [h1, h2]
  · intro m hm
    simp [Mn3_rowR, hm.1, hm.2]

noncomputable def rr (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 2 then (p h)⁻¹ * (9 + (1 + a h) ^ 2) +
      (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * 2 + (s h) ^ 2 * h ^ 2 * 8 + h ^ 4 * 16) +
      1 / (4 * h ^ 2) + 6 - h ^ 2 / p h * 10 else 0) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h * h ^ 3) * ((if k = 12 then (16 / 3 : ℝ) else 0) + (if k = 19 then (32 / 3 : ℝ) else 0)) + h ^ 4 * ((if k = 4 then (32 / 3 : ℝ) else 0)))

noncomputable def ri (h : ℝ) (k : Fin 24) : ℝ :=
  if k = 1 then (p h)⁻¹ * (-6 * (1 + a h)) - 2 + h ^ 2 / p h * 6 else 0

theorem resid_rowR (h : ℝ) (k : Fin 24) :
    resid h 2 k = ((rr h k : ℝ) : ℂ) + ((ri h k : ℝ) : ℂ) * Complex.I := by
  simp only [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_rowR, Mn3_rowR, Mn3sq_rowR, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, rr, ri]
  rcases eq_or_ne k 2 with rfl | h1
  · simp; push_cast; ring
  rcases eq_or_ne k 1 with rfl | h2
  · simp; push_cast; ring
  · simp [h1, h2, Ne.symm h1]
    all_goals (split_ifs <;> push_cast <;> ring)

theorem realify_LL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 2) (Fin.castAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_LR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 2) (Fin.natAdd 24 k) = -ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 2) (Fin.castAdd 24 k) = ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 2) (Fin.natAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem clear_diag (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 2 = B557.pev [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((2 : Fin 24) = 4) by decide, show ¬((2 : Fin 24) = 12) by decide, show ¬((2 : Fin 24) = 19) by decide, if_false]
  unfold a
  rw [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 1 = B557.pev [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [ri, if_true]
  unfold a
  rw [chart_p, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_off (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (c : ℝ) (k : Fin 24) (hk1 : k ≠ 2)
    (hc : c = (if k = 12 then (16 / 3 : ℝ) else 0) + (if k = 19 then (32 / 3 : ℝ) else 0))
    (e : ℝ) (he : e = (if k = 4 then (32 / 3 : ℝ) else 0)) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      lam z * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ *
        ((s (2 * z / (1 + z ^ 2)) * (2 * z / (1 + z ^ 2)) ^ 3) * c +
          (2 * z / (1 + z ^ 2)) ^ 4 * e) := by
  simp only [rr, hk1, if_false, zero_add, hc, he]
  ring

theorem clear_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 4 = B557.pev [0, 0, 0, 0, 6144, 0, 0, 0, -12288, 0, 0, 0, 6144, 0, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 0 4 (by decide) (by simp) (32 / 3 : ℝ) (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 12 = B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 (16 / 3 : ℝ) 12 (by decide) (by simp) 0 (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 19 = B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 (32 / 3 : ℝ) 19 (by decide) (by simp) 0 (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_row (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      (if k = 2 then B557.pev [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] z else 0) +
      (if k = 4 then B557.pev [0, 0, 0, 0, 6144, 0, 0, 0, -12288, 0, 0, 0, 6144, 0, 0, 0, 0] z else 0) +
      (if k = 12 then B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z else 0) +
      (if k = 19 then B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z else 0) := by
  rcases eq_or_ne k 2 with rfl | h2
  · rw [clear_diag z hz0 hz1]; simp
  rcases eq_or_ne k 4 with rfl | h4
  · rw [clear_4 z hz0 hz1]; simp
  rcases eq_or_ne k 12 with rfl | h12
  · rw [clear_12 z hz0 hz1]; simp
  rcases eq_or_ne k 19 with rfl | h19
  · rw [clear_19 z hz0 hz1]; simp
  simp [rr, h2, h4, h12, h19]

theorem clear_row_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * ri (2 * z / (1 + z ^ 2)) k = (if k = 1 then B557.pev [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] z else 0) := by
  rcases eq_or_ne k 1 with rfl | h2
  · rw [clear_im z hz0 hz1]; simp
  simp [ri, h2]

theorem qg2_0 : B557.pget B074.Q_n3g2 0 0 = [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] := by
  decide +kernel

theorem qg2_1 : B557.pget B074.Q_n3g2 0 1 = [0, 0, 0, 0, 6144, 0, 0, 0, -12288, 0, 0, 0, 6144, 0, 0, 0, 0] := by
  decide +kernel

theorem qg2_2 : B557.pget B074.Q_n3g2 0 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg2_3 : B557.pget B074.Q_n3g2 0 3 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by
  decide +kernel

theorem qg2_4 : B557.pget B074.Q_n3g2 0 4 = [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] := by
  decide +kernel

theorem qg2_5 : B557.pget B074.Q_n3g2 0 5 = [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] := by
  decide +kernel

theorem qg2_6 : B557.pget B074.Q_n3g2 0 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg2_7 : B557.pget B074.Q_n3g2 0 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg2_8 : B557.pget B074.Q_n3g2 0 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg2_9 : B557.pget B074.Q_n3g2 0 9 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg26_0 : B557.pget B074.Q_n3g1 5 0 = [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] := by
  decide +kernel

theorem qg26_1 : B557.pget B074.Q_n3g1 5 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg26_2 : B557.pget B074.Q_n3g1 5 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg26_3 : B557.pget B074.Q_n3g1 5 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg26_4 : B557.pget B074.Q_n3g1 5 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg26_5 : B557.pget B074.Q_n3g1 5 5 = [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] := by
  decide +kernel

theorem qg26_6 : B557.pget B074.Q_n3g1 5 6 = [0, 0, 0, 0, 6144, 0, 0, 0, -12288, 0, 0, 0, 6144, 0, 0, 0, 0] := by
  decide +kernel

theorem qg26_7 : B557.pget B074.Q_n3g1 5 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg26_8 : B557.pget B074.Q_n3g1 5 8 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by
  decide +kernel

theorem qg26_9 : B557.pget B074.Q_n3g1 5 9 = [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] := by
  decide +kernel

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 2) (Fin.castAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg2_0, qg2_1, qg2_2, qg2_3, qg2_4, qg2_5, qg2_6, qg2_7, qg2_8, qg2_9] <;> ring

theorem quad_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 2) (Fin.natAdd 24 k) = -(lam z * ri (2 * z / (1 + z ^ 2)) k) := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg2_0, qg2_1, qg2_2, qg2_3, qg2_4, qg2_5, qg2_6, qg2_7, qg2_8, qg2_9] <;> ring

theorem quad_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 2) (Fin.castAdd 24 k) = lam z * ri (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg26_0, qg26_1, qg26_2, qg26_3, qg26_4, qg26_5, qg26_6, qg26_7, qg26_8, qg26_9] <;> ring

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 2) (Fin.natAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg26_0, qg26_1, qg26_2, qg26_3, qg26_4, qg26_5, qg26_6, qg26_7, qg26_8, qg26_9] <;> ring

end R02


theorem literal_low074_mode_3_row_02
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 2 ∨ i.val = 26) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let tab : Fin 8 → B557.Raw3 := ![B074.Q_n3g0, B074.Q_n3g1, B074.Q_n3g2, B074.Q_n3g3, B074.Q_n3g4, B074.Q_n3g5, B074.Q_n3g6, B074.Q_n3g7];
    let Q : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z
      else 0;
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let Fn : Matrix (Fin 24) (Fin 24) ℂ :=
      (Complex.I * (3 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let Mn : Matrix (Fin 24) (Fin 24) ℂ :=
      (3 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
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
  show qmat z i j = lam z * realify (resid (2 * z / (1 + z ^ 2))) i j
  rcases hi with hi | hi
  · obtain rfl : i = Fin.castAdd 24 (2 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R02.realify_LL]; exact R02.quad_LL z hz0 hz1 k
    | right k => rw [R02.realify_LR, mul_neg]; exact R02.quad_LR z hz0 hz1 k
  · obtain rfl : i = Fin.natAdd 24 (2 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R02.realify_RL]; exact R02.quad_RL z hz0 hz1 k
    | right k => rw [R02.realify_RR]; exact R02.quad_RR z hz0 hz1 k


namespace R03


theorem slotR : slot (3 : Fin 24) = 1 := rfl

theorem fibreR : fibre (3 : Fin 24) = 0 := rfl

theorem G_row (k : Fin 24) : G 3 k = 0 := by
  simp [G, L, kr, slotR, fibreR, j_row_slot1, adT_row0]

theorem G_col (k : Fin 24) : G k 3 = 0 := by
  simp [G, L, kr, slotR, fibreR, j_col_slot1, adT_col0]

theorem L_row (k : Fin 24) : L 3 k = 0 := by
  simp [L, kr, slotR, fibreR, adT_row0]

theorem L_col (k : Fin 24) : L k 3 = 0 := by
  simp [L, kr, slotR, fibreR, adT_col0]

theorem base_L_0 (k : Fin 24) : L 0 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_9 (k : Fin 24) : L 9 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_14 (k : Fin 24) : L 14 k = (if k = 13 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_16 (k : Fin 24) : L 16 k = (if k = 17 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_3 (k : Fin 24) : T 3 k = (if k = 8 then (1 : ℝ) else 0) + (if k = 22 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_8 (k : Fin 24) : T 8 k = (if k = 3 then (1 : ℝ) else 0) + (if k = 22 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_22 (k : Fin 24) : T 22 k = (if k = 3 then (-1 : ℝ) else 0) + (if k = 8 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_3 (k : Fin 24) : Tt 3 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_8 (k : Fin 24) : Tt 8 k = (if k = 22 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_18 (k : Fin 24) : Tt 18 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_22 (k : Fin 24) : Tt 22 k = (if k = 8 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_3 (k : Fin 24) : Tx 3 k = (if k = 8 then (1 : ℝ) else 0) + (if k = 22 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_9 (k : Fin 24) : Tx 9 k = (if k = 14 then (1 : ℝ) else 0) + (if k = 16 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_18 (k : Fin 24) : Tx 18 k = (if k = 13 then (1 : ℝ) else 0) + (if k = 17 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_3 (k : Fin 24) : X 3 k = (if k = 18 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_3 (k : Fin 24) : Y 3 k = (if k = 9 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_18 (k : Fin 24) : Y 18 k = (if k = 0 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 3 k = if k = 3 then 2 else 0 := by
  simp [C4, Matrix.mul_apply, base_L_0, base_L_9, base_L_14, base_L_16, base_T_3, base_T_8, base_T_22, base_Tt_3, base_Tt_8, base_Tt_18, base_Tt_22, base_Tx_3, base_Tx_9, base_Tx_18, base_X_3, base_Y_3, base_Y_18,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c2_row (k : Fin 24) : C2 3 k = 0 := by
  simp [C2, Matrix.mul_apply, base_L_0, base_L_9, base_L_14, base_L_16, base_T_3, base_T_8, base_T_22, base_Tt_3, base_Tt_8, base_Tt_18, base_Tt_22, base_Tx_3, base_Tx_9, base_Tx_18, base_X_3, base_Y_3, base_Y_18,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c1_row (k : Fin 24) : C1 3 k =
    (if k = 13 then (16 / 3 : ℝ) else 0) + (if k = 17 then (16 / 3 : ℝ) else 0) := by
  simp [C1, Matrix.mul_apply, base_L_0, base_L_9, base_L_14, base_L_16, base_T_3, base_T_8, base_T_22, base_Tt_3, base_Tt_8, base_Tt_18, base_Tt_22, base_Tx_3, base_Tx_9, base_Tx_18, base_X_3, base_Y_3, base_Y_18,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c0_row (k : Fin 24) : C0 3 k = 0 := by
  simp [C0, Matrix.mul_apply, base_L_0, base_L_9, base_L_14, base_L_16, base_T_3, base_T_8, base_T_22, base_Tt_3, base_Tt_8, base_Tt_18, base_Tt_22, base_Tx_3, base_Tx_9, base_Tx_18, base_X_3, base_Y_3, base_Y_18,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem litN_row (h r : ℝ) (k : Fin 24) :
    ZPN209.litN h r 3 k =
      (r ^ 4 * 2) * (if k = 3 then (1 : ℝ) else 0) +
      (r * h ^ 3) * ((if k = 13 then (16 / 3 : ℝ) else 0) + (if k = 17 then (16 / 3 : ℝ) else 0)) := by
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    c4_row, c2_row, c1_row, c0_row]
  split_ifs <;> ring

theorem gram_row (v : ℝ) (k : Fin 24) :
    ((mode3 v).conjTranspose * mode3 v) 3 k = if k = 3 then (9 : ℂ) else 0 := by
  have hF : ∀ m : Fin 24, mode3 v m 3 = if m = 3 then Complex.I * 3 else 0 := by
    intro m
    rcases eq_or_ne m 3 with rfl | h1
    · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col, L_col]
    · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col, L_col, h1, Matrix.one_apply]
  rw [Matrix.mul_apply, Finset.sum_eq_single (3 : Fin 24)]
  · simp only [Matrix.conjTranspose_apply, hF, if_true]
    rcases eq_or_ne k 3 with rfl | h1
    · simp [hF]; apply Complex.ext <;> simp <;> ring
    · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row, L_row, h1, Matrix.one_apply, Ne.symm h1]
  · intro m _ hm
    simp [Matrix.conjTranspose_apply, hF, hm]
  · simp

theorem Mn3_row (k : Fin 24) : Mn3 3 k = if k = 3 then (3 : ℂ) else 0 := by
  rcases eq_or_ne k 3 with rfl | h1
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row]
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row, h1, Matrix.one_apply, Ne.symm h1]

theorem Mn3sq_row (k : Fin 24) : (Mn3 * Mn3) 3 k = if k = 3 then (9 : ℂ) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (3 : Fin 24)]
  · simp only [Mn3_row, if_true]
    rcases eq_or_ne k 3 with rfl | h1
    · simp; norm_num
    · simp [h1]
  · intro m _ hm
    simp [Mn3_row, hm]
  · simp

noncomputable def rr (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 3 then (p h)⁻¹ * 9 +
      (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * 2) +
      1 / (4 * h ^ 2) + 6 - h ^ 2 / p h * 9 else 0) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h * h ^ 3) * ((if k = 13 then (16 / 3 : ℝ) else 0) + (if k = 17 then (16 / 3 : ℝ) else 0)))

theorem resid_row (h : ℝ) (k : Fin 24) :
    resid h 3 k = ((rr h k : ℝ) : ℂ) := by
  simp only [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_row, Mn3_row, Mn3sq_row, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, rr]
  rcases eq_or_ne k 3 with rfl | h1
  · simp; push_cast; ring
  · simp [h1, Ne.symm h1]
    all_goals (split_ifs <;> push_cast <;> ring)

theorem realify_LL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 3) (Fin.castAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row]
  simp

theorem realify_LR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 3) (Fin.natAdd 24 k) = 0 := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row]
  simp

theorem realify_RL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 3) (Fin.castAdd 24 k) = 0 := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row]
  simp

theorem realify_RR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 3) (Fin.natAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row]
  simp

theorem clear_diag (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 3 = B557.pev [81, 0, 1932, 0, 10468, 0, 1908, 0, -28778, 0, 1908, 0, 10468, 0, 1932, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((3 : Fin 24) = 13) by decide, show ¬((3 : Fin 24) = 17) by decide, if_false]
  rw [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_off (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (c : ℝ) (k : Fin 24) (hk1 : k ≠ 3)
    (hc : c = (if k = 13 then (16 / 3 : ℝ) else 0) + (if k = 17 then (16 / 3 : ℝ) else 0)) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      lam z * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ *
        ((s (2 * z / (1 + z ^ 2)) * (2 * z / (1 + z ^ 2)) ^ 3) * c) := by
  simp only [rr, hk1, if_false, zero_add, hc]
  ring

theorem clear_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 13 = B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 (16 / 3 : ℝ) 13 (by decide) (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 17 = B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 (16 / 3 : ℝ) 17 (by decide) (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_row (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      (if k = 3 then B557.pev [81, 0, 1932, 0, 10468, 0, 1908, 0, -28778, 0, 1908, 0, 10468, 0, 1932, 0, 81] z else 0) +
      (if k = 13 then B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z else 0) +
      (if k = 17 then B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z else 0) := by
  rcases eq_or_ne k 3 with rfl | h3
  · rw [clear_diag z hz0 hz1]; simp
  rcases eq_or_ne k 13 with rfl | h13
  · rw [clear_13 z hz0 hz1]; simp
  rcases eq_or_ne k 17 with rfl | h17
  · rw [clear_17 z hz0 hz1]; simp
  simp [rr, h3, h13, h17]

theorem qg3_0 : B557.pget B074.Q_n3g3 0 0 = [81, 0, 1932, 0, 10468, 0, 1908, 0, -28778, 0, 1908, 0, 10468, 0, 1932, 0, 81] := by
  decide +kernel

theorem qg3_1 : B557.pget B074.Q_n3g3 0 1 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by
  decide +kernel

theorem qg3_2 : B557.pget B074.Q_n3g3 0 2 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by
  decide +kernel

theorem qg3_3 : B557.pget B074.Q_n3g3 0 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg3_4 : B557.pget B074.Q_n3g3 0 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg3_5 : B557.pget B074.Q_n3g3 0 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg3_6 : B557.pget B074.Q_n3g3 0 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg3_7 : B557.pget B074.Q_n3g3 0 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg27_0 : B557.pget B074.Q_n3g0 4 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg27_1 : B557.pget B074.Q_n3g0 4 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg27_2 : B557.pget B074.Q_n3g0 4 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg27_3 : B557.pget B074.Q_n3g0 4 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg27_4 : B557.pget B074.Q_n3g0 4 4 = [81, 0, 1932, 0, 10468, 0, 1908, 0, -28778, 0, 1908, 0, 10468, 0, 1932, 0, 81] := by
  decide +kernel

theorem qg27_5 : B557.pget B074.Q_n3g0 4 5 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by
  decide +kernel

theorem qg27_6 : B557.pget B074.Q_n3g0 4 6 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by
  decide +kernel

theorem qg27_7 : B557.pget B074.Q_n3g0 4 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 3) (Fin.castAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg3_0, qg3_1, qg3_2, qg3_3, qg3_4, qg3_5, qg3_6, qg3_7] <;> ring

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 3) (Fin.natAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg27_0, qg27_1, qg27_2, qg27_3, qg27_4, qg27_5, qg27_6, qg27_7] <;> ring

theorem quad_LR (z : ℝ) (k : Fin 24) :
    qmat z (Fin.castAdd 24 3) (Fin.natAdd 24 k) = 0 := by
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg3_0, qg3_1, qg3_2, qg3_3, qg3_4, qg3_5, qg3_6, qg3_7] <;> ring

theorem quad_RL (z : ℝ) (k : Fin 24) :
    qmat z (Fin.natAdd 24 3) (Fin.castAdd 24 k) = 0 := by
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg27_0, qg27_1, qg27_2, qg27_3, qg27_4, qg27_5, qg27_6, qg27_7] <;> ring

end R03


theorem literal_low074_mode_3_row_03
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 3 ∨ i.val = 27) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let tab : Fin 8 → B557.Raw3 := ![B074.Q_n3g0, B074.Q_n3g1, B074.Q_n3g2, B074.Q_n3g3, B074.Q_n3g4, B074.Q_n3g5, B074.Q_n3g6, B074.Q_n3g7];
    let Q : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z
      else 0;
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let Fn : Matrix (Fin 24) (Fin 24) ℂ :=
      (Complex.I * (3 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let Mn : Matrix (Fin 24) (Fin 24) ℂ :=
      (3 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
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
  show qmat z i j = lam z * realify (resid (2 * z / (1 + z ^ 2))) i j
  rcases hi with hi | hi
  · obtain rfl : i = Fin.castAdd 24 (3 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R03.realify_LL]; exact R03.quad_LL z hz0 hz1 k
    | right k => rw [R03.realify_LR, mul_zero]; exact R03.quad_LR z k
  · obtain rfl : i = Fin.natAdd 24 (3 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R03.realify_RL, mul_zero]; exact R03.quad_RL z k
    | right k => rw [R03.realify_RR]; exact R03.quad_RR z hz0 hz1 k


end CPhysLow074Mode3Rows02_03Clearing240
