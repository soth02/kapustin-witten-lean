import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows04_05Clearing240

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

theorem j_row_one (k : Fin 8) : KWCPhys363.j 1 k = 0 := by
  fin_cases k <;>
    norm_num [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix,
      Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

noncomputable def mode2 (v : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (Complex.I * (2 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
    CPhysOutputHermitianSymmetries134.lift (G + v • L)
noncomputable def Mn2 : Matrix (Fin 24) (Fin 24) ℂ :=
  (2 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
    Complex.I • CPhysOutputHermitianSymmetries134.lift G
noncomputable def resid (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) • ((mode2 (a h)).conjTranspose * mode2 (a h)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
    CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
  ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 +
  (2 : ℂ) • Mn2 - ((h ^ 2 / p h : ℝ) : ℂ) • (Mn2 * Mn2)

noncomputable def realify (A : Matrix (Fin 24) (Fin 24) ℂ) :
    Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
  Fin.addCases
    (fun a => Fin.addCases (fun b => (A a b).re) (fun b => -(A a b).im) c)
    (fun a => Fin.addCases (fun b => (A a b).im) (fun b => (A a b).re) c) r

noncomputable def lam (z : ℝ) : ℝ :=
  16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2

noncomputable def idxL : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]
noncomputable def tabL : Fin 8 → B557.Raw3 := ![B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7]
noncomputable def qmat (z : ℝ) : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
  ∑ b : Fin 8, if i.val ∈ idxL b ∧ j.val ∈ idxL b then
    B557.pev (B557.pget (tabL b) ((idxL b).idxOf i.val) ((idxL b).idxOf j.val)) z
  else 0


namespace R04


theorem L_row_R (k : Fin 24) : L 4 k = if k = 5 then (-1 : ℝ) else 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_P (k : Fin 24) : L 5 k = if k = 4 then (1 : ℝ) else 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row_R (k : Fin 24) : G 4 k = if k = 5 then (-1 : ℝ) else 0 := by
  have h0 : KWCPhys363.j (slot 4) (slot k) = 0 := j_row_one _
  simp [G, kr, h0, L_row_R]

theorem G_row_P (k : Fin 24) : G 5 k = if k = 4 then (1 : ℝ) else 0 := by
  have h0 : KWCPhys363.j (slot 5) (slot k) = 0 := j_row_one _
  simp [G, kr, h0, L_row_P]

theorem G_col_R (k : Fin 24) : G k 4 = if k = 5 then (1 : ℝ) else 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.G_skew 4) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, G_row_R] at ht
  rw [ht]; split_ifs <;> norm_num

theorem L_col_R (k : Fin 24) : L k 4 = if k = 5 then (1 : ℝ) else 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.L_skew 4) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, L_row_R] at ht
  rw [ht]; split_ifs <;> norm_num

theorem base_L_1 (k : Fin 24) : L 1 k = (if k = 2 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_10 (k : Fin 24) : L 10 k = (if k = 11 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_15 (k : Fin 24) : L 15 k = 0 := by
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

theorem base_Tt_19 (k : Fin 24) : Tt 19 k = (if k = 11 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_21 (k : Fin 24) : Tt 21 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_4 (k : Fin 24) : Tx 4 k = (if k = 21 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_10 (k : Fin 24) : Tx 10 k = (if k = 15 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_11 (k : Fin 24) : Tx 11 k = (if k = 12 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_19 (k : Fin 24) : Tx 19 k = (if k = 12 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_4 (k : Fin 24) : X 4 k = (if k = 19 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_4 (k : Fin 24) : Y 4 k = (if k = 10 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_19 (k : Fin 24) : Y 19 k = (if k = 1 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 4 k = if k = 4 then 2 else 0 := by
  simp [C4, Matrix.mul_apply, base_L_1, base_L_10, base_L_15, base_T_2, base_T_4, base_T_21, base_Tt_2, base_Tt_4, base_Tt_19, base_Tt_21, base_Tx_4, base_Tx_10, base_Tx_11, base_Tx_19, base_X_4, base_Y_4, base_Y_19,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c2_row (k : Fin 24) : C2 4 k = if k = 4 then 8 else 0 := by
  simp [C2, Matrix.mul_apply, base_L_1, base_L_10, base_L_15, base_T_2, base_T_4, base_T_21, base_Tt_2, base_Tt_4, base_Tt_19, base_Tt_21, base_Tx_4, base_Tx_10, base_Tx_11, base_Tx_19, base_X_4, base_Y_4, base_Y_19,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c1_row (k : Fin 24) : C1 4 k =
    (if k = 11 then (-(32 / 3 : ℝ)) else 0) + (if k = 12 then (-(16 / 3 : ℝ)) else 0) := by
  simp [C1, Matrix.mul_apply, base_L_1, base_L_10, base_L_15, base_T_2, base_T_4, base_T_21, base_Tt_2, base_Tt_4, base_Tt_19, base_Tt_21, base_Tx_4, base_Tx_10, base_Tx_11, base_Tx_19, base_X_4, base_Y_4, base_Y_19,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c0_row (k : Fin 24) : C0 4 k =
    (if k = 2 then (32 / 3 : ℝ) else 0) + (if k = 4 then (16 : ℝ) else 0) := by
  simp [C0, Matrix.mul_apply, base_L_1, base_L_10, base_L_15, base_T_2, base_T_4, base_T_21, base_Tt_2, base_Tt_4, base_Tt_19, base_Tt_21, base_Tx_4, base_Tx_10, base_Tx_11, base_Tx_19, base_X_4, base_Y_4, base_Y_19,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem litN_row (h r : ℝ) (k : Fin 24) :
    ZPN209.litN h r 4 k =
      (r ^ 4 * 2 + r ^ 2 * h ^ 2 * 8 + h ^ 4 * 16) * (if k = 4 then (1 : ℝ) else 0) +
      (r * h ^ 3) * ((if k = 11 then (-(32 / 3 : ℝ)) else 0) + (if k = 12 then (-(16 / 3 : ℝ)) else 0)) +
      h ^ 4 * ((if k = 2 then (32 / 3 : ℝ) else 0)) := by
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    c4_row, c2_row, c1_row, c0_row]
  split_ifs <;> ring

theorem mode2_rowR (v : ℝ) (k : Fin 24) : mode2 v 4 k =
    (if k = 4 then Complex.I * 2 else 0) + (if k = 5 then (((-(1 + v)) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 4 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R]
  rcases eq_or_ne k 5 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R]; try ring
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem mode2_rowP (v : ℝ) (k : Fin 24) : mode2 v 5 k =
    (if k = 5 then Complex.I * 2 else 0) + (if k = 4 then (((1 + v) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 5 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P]
  rcases eq_or_ne k 4 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P]; try ring
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem mode2_colR (v : ℝ) (m : Fin 24) : mode2 v m 4 =
    (if m = 4 then Complex.I * 2 else 0) + (if m = 5 then (((1 + v) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne m 4 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R]
  rcases eq_or_ne m 5 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R]; try ring
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R, h1, h2,
      Matrix.one_apply]

theorem Mn2_rowR (k : Fin 24) : Mn2 4 k =
    (if k = 4 then (2 : ℂ) else 0) + (if k = 5 then Complex.I else 0) := by
  rcases eq_or_ne k 4 with rfl | h1
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_R]
  rcases eq_or_ne k 5 with rfl | h2
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_R]
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_R, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem Mn2_rowP (k : Fin 24) : Mn2 5 k =
    (if k = 5 then (2 : ℂ) else 0) + (if k = 4 then -Complex.I else 0) := by
  rcases eq_or_ne k 5 with rfl | h1
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_P]
  rcases eq_or_ne k 4 with rfl | h2
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_P]
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_P, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem gram_rowR (v : ℝ) (k : Fin 24) :
    ((mode2 v).conjTranspose * mode2 v) 4 k =
      (if k = 4 then ((4 + (1 + v) ^ 2 : ℝ) : ℂ) else 0) +
      (if k = 5 then ((4 * (1 + v) : ℝ) : ℂ) * Complex.I else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (4 : Fin 24) (5 : Fin 24) (by decide)]
  · simp only [Matrix.conjTranspose_apply, mode2_colR, mode2_rowR, mode2_rowP]
    rcases eq_or_ne k 4 with rfl | h1
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    rcases eq_or_ne k 5 with rfl | h2
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    · simp [h1, h2]
  · intro m hm
    simp [Matrix.conjTranspose_apply, mode2_colR, hm.1, hm.2]

theorem Mn2sq_rowR (k : Fin 24) : (Mn2 * Mn2) 4 k =
    (if k = 4 then (5 : ℂ) else 0) + (if k = 5 then 4 * Complex.I else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (4 : Fin 24) (5 : Fin 24) (by decide)]
  · simp only [Mn2_rowR, Mn2_rowP]
    rcases eq_or_ne k 4 with rfl | h1
    · simp; apply Complex.ext <;> simp <;> ring
    rcases eq_or_ne k 5 with rfl | h2
    · simp; try ring
    · simp [h1, h2]
  · intro m hm
    simp [Mn2_rowR, hm.1, hm.2]

noncomputable def rr (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 4 then (p h)⁻¹ * (4 + (1 + a h) ^ 2) +
      (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * 2 + (s h) ^ 2 * h ^ 2 * 8 + h ^ 4 * 16) +
      1 / (4 * h ^ 2) + 4 - h ^ 2 / p h * 5 else 0) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h * h ^ 3) * ((if k = 11 then (-(32 / 3 : ℝ)) else 0) + (if k = 12 then (-(16 / 3 : ℝ)) else 0)) + h ^ 4 * ((if k = 2 then (32 / 3 : ℝ) else 0)))

noncomputable def ri (h : ℝ) (k : Fin 24) : ℝ :=
  if k = 5 then (p h)⁻¹ * (4 * (1 + a h)) + 2 - h ^ 2 / p h * 4 else 0

theorem resid_rowR (h : ℝ) (k : Fin 24) :
    resid h 4 k = ((rr h k : ℝ) : ℂ) + ((ri h k : ℝ) : ℂ) * Complex.I := by
  simp only [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_rowR, Mn2_rowR, Mn2sq_rowR, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, rr, ri]
  rcases eq_or_ne k 4 with rfl | h1
  · simp; push_cast; ring
  rcases eq_or_ne k 5 with rfl | h2
  · simp; push_cast; ring
  · simp [h1, h2, Ne.symm h1]
    all_goals (split_ifs <;> push_cast <;> ring)

theorem realify_LL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 4) (Fin.castAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_LR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 4) (Fin.natAdd 24 k) = -ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 4) (Fin.castAdd 24 k) = ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 4) (Fin.natAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem clear_diag (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 4 = B557.pev [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((4 : Fin 24) = 2) by decide, show ¬((4 : Fin 24) = 11) by decide, show ¬((4 : Fin 24) = 12) by decide, if_false]
  unfold a
  rw [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 5 = B557.pev [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] z := by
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

theorem clear_off (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (c : ℝ) (k : Fin 24) (hk1 : k ≠ 4)
    (hc : c = (if k = 11 then (-(32 / 3 : ℝ)) else 0) + (if k = 12 then (-(16 / 3 : ℝ)) else 0))
    (e : ℝ) (he : e = (if k = 2 then (32 / 3 : ℝ) else 0)) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      lam z * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ *
        ((s (2 * z / (1 + z ^ 2)) * (2 * z / (1 + z ^ 2)) ^ 3) * c +
          (2 * z / (1 + z ^ 2)) ^ 4 * e) := by
  simp only [rr, hk1, if_false, zero_add, hc, he]
  ring

theorem clear_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 2 = B557.pev [0, 0, 0, 0, 6144, 0, 0, 0, -12288, 0, 0, 0, 6144, 0, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 0 2 (by decide) (by simp) (32 / 3 : ℝ) (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 11 = B557.pev [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 (-(32 / 3 : ℝ)) 11 (by decide) (by simp) 0 (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 12 = B557.pev [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 (-(16 / 3 : ℝ)) 12 (by decide) (by simp) 0 (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_row (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      (if k = 4 then B557.pev [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] z else 0) +
      (if k = 2 then B557.pev [0, 0, 0, 0, 6144, 0, 0, 0, -12288, 0, 0, 0, 6144, 0, 0, 0, 0] z else 0) +
      (if k = 11 then B557.pev [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] z else 0) +
      (if k = 12 then B557.pev [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] z else 0) := by
  rcases eq_or_ne k 4 with rfl | h4
  · rw [clear_diag z hz0 hz1]; simp
  rcases eq_or_ne k 2 with rfl | h2
  · rw [clear_2 z hz0 hz1]; simp
  rcases eq_or_ne k 11 with rfl | h11
  · rw [clear_11 z hz0 hz1]; simp
  rcases eq_or_ne k 12 with rfl | h12
  · rw [clear_12 z hz0 hz1]; simp
  simp [rr, h4, h2, h11, h12]

theorem clear_row_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * ri (2 * z / (1 + z ^ 2)) k = (if k = 5 then B557.pev [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] z else 0) := by
  rcases eq_or_ne k 5 with rfl | h2
  · rw [clear_im z hz0 hz1]; simp
  simp [ri, h2]

theorem qg4_0 : B557.pget B074.Q_n2g2 1 0 = [0, 0, 0, 0, 6144, 0, 0, 0, -12288, 0, 0, 0, 6144, 0, 0, 0, 0] := by
  decide +kernel

theorem qg4_1 : B557.pget B074.Q_n2g2 1 1 = [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] := by
  decide +kernel

theorem qg4_2 : B557.pget B074.Q_n2g2 1 2 = [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] := by
  decide +kernel

theorem qg4_3 : B557.pget B074.Q_n2g2 1 3 = [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] := by
  decide +kernel

theorem qg4_4 : B557.pget B074.Q_n2g2 1 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg4_5 : B557.pget B074.Q_n2g2 1 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg4_6 : B557.pget B074.Q_n2g2 1 6 = [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] := by
  decide +kernel

theorem qg4_7 : B557.pget B074.Q_n2g2 1 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg4_8 : B557.pget B074.Q_n2g2 1 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg4_9 : B557.pget B074.Q_n2g2 1 9 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg28_0 : B557.pget B074.Q_n2g1 6 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg28_1 : B557.pget B074.Q_n2g1 6 1 = [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] := by
  decide +kernel

theorem qg28_2 : B557.pget B074.Q_n2g1 6 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg28_3 : B557.pget B074.Q_n2g1 6 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg28_4 : B557.pget B074.Q_n2g1 6 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg28_5 : B557.pget B074.Q_n2g1 6 5 = [0, 0, 0, 0, 6144, 0, 0, 0, -12288, 0, 0, 0, 6144, 0, 0, 0, 0] := by
  decide +kernel

theorem qg28_6 : B557.pget B074.Q_n2g1 6 6 = [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] := by
  decide +kernel

theorem qg28_7 : B557.pget B074.Q_n2g1 6 7 = [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] := by
  decide +kernel

theorem qg28_8 : B557.pget B074.Q_n2g1 6 8 = [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] := by
  decide +kernel

theorem qg28_9 : B557.pget B074.Q_n2g1 6 9 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 4) (Fin.castAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg4_0, qg4_1, qg4_2, qg4_3, qg4_4, qg4_5, qg4_6, qg4_7, qg4_8, qg4_9] <;> ring

theorem quad_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 4) (Fin.natAdd 24 k) = -(lam z * ri (2 * z / (1 + z ^ 2)) k) := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg4_0, qg4_1, qg4_2, qg4_3, qg4_4, qg4_5, qg4_6, qg4_7, qg4_8, qg4_9] <;> ring

theorem quad_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 4) (Fin.castAdd 24 k) = lam z * ri (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg28_0, qg28_1, qg28_2, qg28_3, qg28_4, qg28_5, qg28_6, qg28_7, qg28_8, qg28_9] <;> ring

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 4) (Fin.natAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg28_0, qg28_1, qg28_2, qg28_3, qg28_4, qg28_5, qg28_6, qg28_7, qg28_8, qg28_9] <;> ring

end R04


theorem literal_low074_mode_2_row_04
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 4 ∨ i.val = 28) :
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
  show qmat z i j = lam z * realify (resid (2 * z / (1 + z ^ 2))) i j
  rcases hi with hi | hi
  · obtain rfl : i = Fin.castAdd 24 (4 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R04.realify_LL]; exact R04.quad_LL z hz0 hz1 k
    | right k => rw [R04.realify_LR, mul_neg]; exact R04.quad_LR z hz0 hz1 k
  · obtain rfl : i = Fin.natAdd 24 (4 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R04.realify_RL]; exact R04.quad_RL z hz0 hz1 k
    | right k => rw [R04.realify_RR]; exact R04.quad_RR z hz0 hz1 k


namespace R05


theorem L_row_R (k : Fin 24) : L 5 k = if k = 4 then (1 : ℝ) else 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_P (k : Fin 24) : L 4 k = if k = 5 then (-1 : ℝ) else 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row_R (k : Fin 24) : G 5 k = if k = 4 then (1 : ℝ) else 0 := by
  have h0 : KWCPhys363.j (slot 5) (slot k) = 0 := j_row_one _
  simp [G, kr, h0, L_row_R]

theorem G_row_P (k : Fin 24) : G 4 k = if k = 5 then (-1 : ℝ) else 0 := by
  have h0 : KWCPhys363.j (slot 4) (slot k) = 0 := j_row_one _
  simp [G, kr, h0, L_row_P]

theorem G_col_R (k : Fin 24) : G k 5 = if k = 4 then (-1 : ℝ) else 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.G_skew 5) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, G_row_R] at ht
  rw [ht]; split_ifs <;> norm_num

theorem L_col_R (k : Fin 24) : L k 5 = if k = 4 then (-1 : ℝ) else 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.L_skew 5) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, L_row_R] at ht
  rw [ht]; split_ifs <;> norm_num

theorem base_L_2 (k : Fin 24) : L 2 k = (if k = 1 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_11 (k : Fin 24) : L 11 k = (if k = 10 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_12 (k : Fin 24) : L 12 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_1 (k : Fin 24) : T 1 k = (if k = 5 then (-1 : ℝ) else 0) + (if k = 6 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_5 (k : Fin 24) : T 5 k = (if k = 1 then (-1 : ℝ) else 0) + (if k = 6 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_6 (k : Fin 24) : T 6 k = (if k = 1 then (-1 : ℝ) else 0) + (if k = 5 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_1 (k : Fin 24) : Tt 1 k = (if k = 5 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_5 (k : Fin 24) : Tt 5 k = (if k = 1 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_6 (k : Fin 24) : Tt 6 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_20 (k : Fin 24) : Tt 20 k = (if k = 10 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_5 (k : Fin 24) : Tx 5 k = (if k = 6 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_10 (k : Fin 24) : Tx 10 k = (if k = 15 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_11 (k : Fin 24) : Tx 11 k = (if k = 12 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_20 (k : Fin 24) : Tx 20 k = (if k = 15 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_5 (k : Fin 24) : X 5 k = (if k = 20 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_5 (k : Fin 24) : Y 5 k = (if k = 11 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_20 (k : Fin 24) : Y 20 k = (if k = 2 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 5 k = if k = 5 then 2 else 0 := by
  simp [C4, Matrix.mul_apply, base_L_2, base_L_11, base_L_12, base_T_1, base_T_5, base_T_6, base_Tt_1, base_Tt_5, base_Tt_6, base_Tt_20, base_Tx_5, base_Tx_10, base_Tx_11, base_Tx_20, base_X_5, base_Y_5, base_Y_20,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c2_row (k : Fin 24) : C2 5 k = if k = 5 then 8 else 0 := by
  simp [C2, Matrix.mul_apply, base_L_2, base_L_11, base_L_12, base_T_1, base_T_5, base_T_6, base_Tt_1, base_Tt_5, base_Tt_6, base_Tt_20, base_Tx_5, base_Tx_10, base_Tx_11, base_Tx_20, base_X_5, base_Y_5, base_Y_20,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c1_row (k : Fin 24) : C1 5 k =
    (if k = 10 then (32 / 3 : ℝ) else 0) + (if k = 15 then (-(16 / 3 : ℝ)) else 0) := by
  simp [C1, Matrix.mul_apply, base_L_2, base_L_11, base_L_12, base_T_1, base_T_5, base_T_6, base_Tt_1, base_Tt_5, base_Tt_6, base_Tt_20, base_Tx_5, base_Tx_10, base_Tx_11, base_Tx_20, base_X_5, base_Y_5, base_Y_20,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c0_row (k : Fin 24) : C0 5 k =
    (if k = 1 then (-(32 / 3 : ℝ)) else 0) + (if k = 5 then (16 : ℝ) else 0) := by
  simp [C0, Matrix.mul_apply, base_L_2, base_L_11, base_L_12, base_T_1, base_T_5, base_T_6, base_Tt_1, base_Tt_5, base_Tt_6, base_Tt_20, base_Tx_5, base_Tx_10, base_Tx_11, base_Tx_20, base_X_5, base_Y_5, base_Y_20,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem litN_row (h r : ℝ) (k : Fin 24) :
    ZPN209.litN h r 5 k =
      (r ^ 4 * 2 + r ^ 2 * h ^ 2 * 8 + h ^ 4 * 16) * (if k = 5 then (1 : ℝ) else 0) +
      (r * h ^ 3) * ((if k = 10 then (32 / 3 : ℝ) else 0) + (if k = 15 then (-(16 / 3 : ℝ)) else 0)) +
      h ^ 4 * ((if k = 1 then (-(32 / 3 : ℝ)) else 0)) := by
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    c4_row, c2_row, c1_row, c0_row]
  split_ifs <;> ring

theorem mode2_rowR (v : ℝ) (k : Fin 24) : mode2 v 5 k =
    (if k = 5 then Complex.I * 2 else 0) + (if k = 4 then (((1 + v) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 5 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R]
  rcases eq_or_ne k 4 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R]; try ring
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem mode2_rowP (v : ℝ) (k : Fin 24) : mode2 v 4 k =
    (if k = 4 then Complex.I * 2 else 0) + (if k = 5 then (((-(1 + v)) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 4 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P]
  rcases eq_or_ne k 5 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P]; try ring
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem mode2_colR (v : ℝ) (m : Fin 24) : mode2 v m 5 =
    (if m = 5 then Complex.I * 2 else 0) + (if m = 4 then (((-(1 + v)) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne m 5 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R]
  rcases eq_or_ne m 4 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R]; try ring
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R, h1, h2,
      Matrix.one_apply]

theorem Mn2_rowR (k : Fin 24) : Mn2 5 k =
    (if k = 5 then (2 : ℂ) else 0) + (if k = 4 then -Complex.I else 0) := by
  rcases eq_or_ne k 5 with rfl | h1
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_R]
  rcases eq_or_ne k 4 with rfl | h2
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_R]
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_R, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem Mn2_rowP (k : Fin 24) : Mn2 4 k =
    (if k = 4 then (2 : ℂ) else 0) + (if k = 5 then Complex.I else 0) := by
  rcases eq_or_ne k 4 with rfl | h1
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_P]
  rcases eq_or_ne k 5 with rfl | h2
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_P]
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_P, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem gram_rowR (v : ℝ) (k : Fin 24) :
    ((mode2 v).conjTranspose * mode2 v) 5 k =
      (if k = 5 then ((4 + (1 + v) ^ 2 : ℝ) : ℂ) else 0) +
      (if k = 4 then ((-4 * (1 + v) : ℝ) : ℂ) * Complex.I else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (5 : Fin 24) (4 : Fin 24) (by decide)]
  · simp only [Matrix.conjTranspose_apply, mode2_colR, mode2_rowR, mode2_rowP]
    rcases eq_or_ne k 5 with rfl | h1
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    rcases eq_or_ne k 4 with rfl | h2
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    · simp [h1, h2]
  · intro m hm
    simp [Matrix.conjTranspose_apply, mode2_colR, hm.1, hm.2]

theorem Mn2sq_rowR (k : Fin 24) : (Mn2 * Mn2) 5 k =
    (if k = 5 then (5 : ℂ) else 0) + (if k = 4 then -(4 * Complex.I) else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (5 : Fin 24) (4 : Fin 24) (by decide)]
  · simp only [Mn2_rowR, Mn2_rowP]
    rcases eq_or_ne k 5 with rfl | h1
    · simp; apply Complex.ext <;> simp <;> ring
    rcases eq_or_ne k 4 with rfl | h2
    · simp; try ring
    · simp [h1, h2]
  · intro m hm
    simp [Mn2_rowR, hm.1, hm.2]

noncomputable def rr (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 5 then (p h)⁻¹ * (4 + (1 + a h) ^ 2) +
      (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * 2 + (s h) ^ 2 * h ^ 2 * 8 + h ^ 4 * 16) +
      1 / (4 * h ^ 2) + 4 - h ^ 2 / p h * 5 else 0) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h * h ^ 3) * ((if k = 10 then (32 / 3 : ℝ) else 0) + (if k = 15 then (-(16 / 3 : ℝ)) else 0)) + h ^ 4 * ((if k = 1 then (-(32 / 3 : ℝ)) else 0)))

noncomputable def ri (h : ℝ) (k : Fin 24) : ℝ :=
  if k = 4 then (p h)⁻¹ * (-4 * (1 + a h)) - 2 + h ^ 2 / p h * 4 else 0

theorem resid_rowR (h : ℝ) (k : Fin 24) :
    resid h 5 k = ((rr h k : ℝ) : ℂ) + ((ri h k : ℝ) : ℂ) * Complex.I := by
  simp only [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_rowR, Mn2_rowR, Mn2sq_rowR, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, rr, ri]
  rcases eq_or_ne k 5 with rfl | h1
  · simp; push_cast; ring
  rcases eq_or_ne k 4 with rfl | h2
  · simp; push_cast; ring
  · simp [h1, h2, Ne.symm h1]
    all_goals (split_ifs <;> push_cast <;> ring)

theorem realify_LL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 5) (Fin.castAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_LR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 5) (Fin.natAdd 24 k) = -ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 5) (Fin.castAdd 24 k) = ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 5) (Fin.natAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem clear_diag (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 5 = B557.pev [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((5 : Fin 24) = 1) by decide, show ¬((5 : Fin 24) = 10) by decide, show ¬((5 : Fin 24) = 15) by decide, if_false]
  unfold a
  rw [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 4 = B557.pev [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] z := by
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

theorem clear_off (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (c : ℝ) (k : Fin 24) (hk1 : k ≠ 5)
    (hc : c = (if k = 10 then (32 / 3 : ℝ) else 0) + (if k = 15 then (-(16 / 3 : ℝ)) else 0))
    (e : ℝ) (he : e = (if k = 1 then (-(32 / 3 : ℝ)) else 0)) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      lam z * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ *
        ((s (2 * z / (1 + z ^ 2)) * (2 * z / (1 + z ^ 2)) ^ 3) * c +
          (2 * z / (1 + z ^ 2)) ^ 4 * e) := by
  simp only [rr, hk1, if_false, zero_add, hc, he]
  ring

theorem clear_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 1 = B557.pev [0, 0, 0, 0, -6144, 0, 0, 0, 12288, 0, 0, 0, -6144, 0, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 0 1 (by decide) (by simp) (-(32 / 3 : ℝ)) (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 10 = B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 (32 / 3 : ℝ) 10 (by decide) (by simp) 0 (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 15 = B557.pev [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 (-(16 / 3 : ℝ)) 15 (by decide) (by simp) 0 (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_row (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      (if k = 5 then B557.pev [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] z else 0) +
      (if k = 1 then B557.pev [0, 0, 0, 0, -6144, 0, 0, 0, 12288, 0, 0, 0, -6144, 0, 0, 0, 0] z else 0) +
      (if k = 10 then B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z else 0) +
      (if k = 15 then B557.pev [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] z else 0) := by
  rcases eq_or_ne k 5 with rfl | h5
  · rw [clear_diag z hz0 hz1]; simp
  rcases eq_or_ne k 1 with rfl | h1
  · rw [clear_1 z hz0 hz1]; simp
  rcases eq_or_ne k 10 with rfl | h10
  · rw [clear_10 z hz0 hz1]; simp
  rcases eq_or_ne k 15 with rfl | h15
  · rw [clear_15 z hz0 hz1]; simp
  simp [rr, h5, h1, h10, h15]

theorem clear_row_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * ri (2 * z / (1 + z ^ 2)) k = (if k = 4 then B557.pev [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] z else 0) := by
  rcases eq_or_ne k 4 with rfl | h2
  · rw [clear_im z hz0 hz1]; simp
  simp [ri, h2]

theorem qg5_0 : B557.pget B074.Q_n2g1 1 0 = [0, 0, 0, 0, -6144, 0, 0, 0, 12288, 0, 0, 0, -6144, 0, 0, 0, 0] := by
  decide +kernel

theorem qg5_1 : B557.pget B074.Q_n2g1 1 1 = [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] := by
  decide +kernel

theorem qg5_2 : B557.pget B074.Q_n2g1 1 2 = [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] := by
  decide +kernel

theorem qg5_3 : B557.pget B074.Q_n2g1 1 3 = [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] := by
  decide +kernel

theorem qg5_4 : B557.pget B074.Q_n2g1 1 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg5_5 : B557.pget B074.Q_n2g1 1 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg5_6 : B557.pget B074.Q_n2g1 1 6 = [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] := by
  decide +kernel

theorem qg5_7 : B557.pget B074.Q_n2g1 1 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg5_8 : B557.pget B074.Q_n2g1 1 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg5_9 : B557.pget B074.Q_n2g1 1 9 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg29_0 : B557.pget B074.Q_n2g2 6 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg29_1 : B557.pget B074.Q_n2g2 6 1 = [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] := by
  decide +kernel

theorem qg29_2 : B557.pget B074.Q_n2g2 6 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg29_3 : B557.pget B074.Q_n2g2 6 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg29_4 : B557.pget B074.Q_n2g2 6 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg29_5 : B557.pget B074.Q_n2g2 6 5 = [0, 0, 0, 0, -6144, 0, 0, 0, 12288, 0, 0, 0, -6144, 0, 0, 0, 0] := by
  decide +kernel

theorem qg29_6 : B557.pget B074.Q_n2g2 6 6 = [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] := by
  decide +kernel

theorem qg29_7 : B557.pget B074.Q_n2g2 6 7 = [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] := by
  decide +kernel

theorem qg29_8 : B557.pget B074.Q_n2g2 6 8 = [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] := by
  decide +kernel

theorem qg29_9 : B557.pget B074.Q_n2g2 6 9 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 5) (Fin.castAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg5_0, qg5_1, qg5_2, qg5_3, qg5_4, qg5_5, qg5_6, qg5_7, qg5_8, qg5_9] <;> ring

theorem quad_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 5) (Fin.natAdd 24 k) = -(lam z * ri (2 * z / (1 + z ^ 2)) k) := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg5_0, qg5_1, qg5_2, qg5_3, qg5_4, qg5_5, qg5_6, qg5_7, qg5_8, qg5_9] <;> ring

theorem quad_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 5) (Fin.castAdd 24 k) = lam z * ri (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg29_0, qg29_1, qg29_2, qg29_3, qg29_4, qg29_5, qg29_6, qg29_7, qg29_8, qg29_9] <;> ring

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 5) (Fin.natAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg29_0, qg29_1, qg29_2, qg29_3, qg29_4, qg29_5, qg29_6, qg29_7, qg29_8, qg29_9] <;> ring

end R05


theorem literal_low074_mode_2_row_05
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 5 ∨ i.val = 29) :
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
  show qmat z i j = lam z * realify (resid (2 * z / (1 + z ^ 2))) i j
  rcases hi with hi | hi
  · obtain rfl : i = Fin.castAdd 24 (5 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R05.realify_LL]; exact R05.quad_LL z hz0 hz1 k
    | right k => rw [R05.realify_LR, mul_neg]; exact R05.quad_LR z hz0 hz1 k
  · obtain rfl : i = Fin.natAdd 24 (5 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R05.realify_RL]; exact R05.quad_RL z hz0 hz1 k
    | right k => rw [R05.realify_RR]; exact R05.quad_RR z hz0 hz1 k


end CPhysLow074Mode2Rows04_05Clearing240
