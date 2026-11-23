import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows16_17Clearing240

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

theorem j_row_five (k : Fin 8) : KWCPhys363.j 5 k = 0 := by
  fin_cases k <;>
    simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight]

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


namespace R16


theorem L_row_R (k : Fin 24) : L 16 k = if k = 17 then (-1 : ℝ) else 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_P (k : Fin 24) : L 17 k = if k = 16 then (1 : ℝ) else 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row_R (k : Fin 24) : G 16 k = if k = 17 then (-1 : ℝ) else 0 := by
  have h0 : KWCPhys363.j (slot 16) (slot k) = 0 := j_row_five _
  simp [G, kr, h0, L_row_R]

theorem G_row_P (k : Fin 24) : G 17 k = if k = 16 then (1 : ℝ) else 0 := by
  have h0 : KWCPhys363.j (slot 17) (slot k) = 0 := j_row_five _
  simp [G, kr, h0, L_row_P]

theorem G_col_R (k : Fin 24) : G k 16 = if k = 17 then (1 : ℝ) else 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.G_skew 16) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, G_row_R] at ht
  rw [ht]; split_ifs <;> norm_num

theorem L_col_R (k : Fin 24) : L k 16 = if k = 17 then (1 : ℝ) else 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.L_skew 16) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, L_row_R] at ht
  rw [ht]; split_ifs <;> norm_num

theorem base_L_3 (k : Fin 24) : L 3 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_13 (k : Fin 24) : L 13 k = (if k = 14 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_22 (k : Fin 24) : L 22 k = (if k = 23 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_9 (k : Fin 24) : T 9 k = (if k = 14 then (1 : ℝ) else 0) + (if k = 16 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_14 (k : Fin 24) : T 14 k = (if k = 9 then (1 : ℝ) else 0) + (if k = 16 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_16 (k : Fin 24) : T 16 k = (if k = 9 then (-1 : ℝ) else 0) + (if k = 14 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_7 (k : Fin 24) : Tt 7 k = (if k = 23 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_9 (k : Fin 24) : Tt 9 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_14 (k : Fin 24) : Tt 14 k = (if k = 16 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_16 (k : Fin 24) : Tt 16 k = (if k = 14 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_7 (k : Fin 24) : Tx 7 k = (if k = 0 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_16 (k : Fin 24) : Tx 16 k = (if k = 9 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_22 (k : Fin 24) : Tx 22 k = (if k = 3 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_23 (k : Fin 24) : Tx 23 k = (if k = 0 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_16 (k : Fin 24) : X 16 k = (if k = 7 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_7 (k : Fin 24) : Y 7 k = (if k = 13 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_16 (k : Fin 24) : Y 16 k = (if k = 22 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 16 k =
    (if k = 9 then (-2 : ℝ) else 0) + (if k = 14 then (-2 : ℝ) else 0) + (if k = 16 then (2 : ℝ) else 0) := by
  simp [C4, Matrix.mul_apply, base_L_3, base_L_13, base_L_22, base_T_9, base_T_14, base_T_16, base_Tt_7, base_Tt_9, base_Tt_14, base_Tt_16, base_Tx_7, base_Tx_16, base_Tx_22, base_Tx_23, base_X_16, base_Y_7, base_Y_16,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c2_row (k : Fin 24) : C2 16 k =
    (if k = 9 then (-8 : ℝ) else 0) + (if k = 16 then (8 : ℝ) else 0) := by
  simp [C2, Matrix.mul_apply, base_L_3, base_L_13, base_L_22, base_T_9, base_T_14, base_T_16, base_Tt_7, base_Tt_9, base_Tt_14, base_Tt_16, base_Tx_7, base_Tx_16, base_Tx_22, base_Tx_23, base_X_16, base_Y_7, base_Y_16,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c1_row (k : Fin 24) : C1 16 k =
    (if k = 0 then (16 / 3 : ℝ) else 0) := by
  simp [C1, Matrix.mul_apply, base_L_3, base_L_13, base_L_22, base_T_9, base_T_14, base_T_16, base_Tt_7, base_Tt_9, base_Tt_14, base_Tt_16, base_Tx_7, base_Tx_16, base_Tx_22, base_Tx_23, base_X_16, base_Y_7, base_Y_16,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c0_row (k : Fin 24) : C0 16 k =
    (if k = 16 then (16 : ℝ) else 0) := by
  simp [C0, Matrix.mul_apply, base_L_3, base_L_13, base_L_22, base_T_9, base_T_14, base_T_16, base_Tt_7, base_Tt_9, base_Tt_14, base_Tt_16, base_Tx_7, base_Tx_16, base_Tx_22, base_Tx_23, base_X_16, base_Y_7, base_Y_16,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem litN_row (h r : ℝ) (k : Fin 24) :
    ZPN209.litN h r 16 k =
      (r ^ 4 * 2 + r ^ 2 * h ^ 2 * 8 + h ^ 4 * 16) * (if k = 16 then (1 : ℝ) else 0) +
      r ^ 4 * ((if k = 9 then (-2 : ℝ) else 0) + (if k = 14 then (-2 : ℝ) else 0)) + (r ^ 2 * h ^ 2) * ((if k = 9 then (-8 : ℝ) else 0)) +
      (r * h ^ 3) * ((if k = 0 then (16 / 3 : ℝ) else 0)) +
      h ^ 4 * (0) := by
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    c4_row, c2_row, c1_row, c0_row]
  split_ifs <;> ring

theorem mode2_rowR (v : ℝ) (k : Fin 24) : mode2 v 16 k =
    (if k = 16 then Complex.I * 2 else 0) + (if k = 17 then (((-(1 + v)) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 16 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R]
  rcases eq_or_ne k 17 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R]; try ring
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem mode2_rowP (v : ℝ) (k : Fin 24) : mode2 v 17 k =
    (if k = 17 then Complex.I * 2 else 0) + (if k = 16 then (((1 + v) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 17 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P]
  rcases eq_or_ne k 16 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P]; try ring
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem mode2_colR (v : ℝ) (m : Fin 24) : mode2 v m 16 =
    (if m = 16 then Complex.I * 2 else 0) + (if m = 17 then (((1 + v) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne m 16 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R]
  rcases eq_or_ne m 17 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R]; try ring
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R, h1, h2,
      Matrix.one_apply]

theorem Mn2_rowR (k : Fin 24) : Mn2 16 k =
    (if k = 16 then (2 : ℂ) else 0) + (if k = 17 then Complex.I else 0) := by
  rcases eq_or_ne k 16 with rfl | h1
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_R]
  rcases eq_or_ne k 17 with rfl | h2
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_R]
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_R, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem Mn2_rowP (k : Fin 24) : Mn2 17 k =
    (if k = 17 then (2 : ℂ) else 0) + (if k = 16 then -Complex.I else 0) := by
  rcases eq_or_ne k 17 with rfl | h1
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_P]
  rcases eq_or_ne k 16 with rfl | h2
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_P]
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_P, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem gram_rowR (v : ℝ) (k : Fin 24) :
    ((mode2 v).conjTranspose * mode2 v) 16 k =
      (if k = 16 then ((4 + (1 + v) ^ 2 : ℝ) : ℂ) else 0) +
      (if k = 17 then ((4 * (1 + v) : ℝ) : ℂ) * Complex.I else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (16 : Fin 24) (17 : Fin 24) (by decide)]
  · simp only [Matrix.conjTranspose_apply, mode2_colR, mode2_rowR, mode2_rowP]
    rcases eq_or_ne k 16 with rfl | h1
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    rcases eq_or_ne k 17 with rfl | h2
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    · simp [h1, h2]
  · intro m hm
    simp [Matrix.conjTranspose_apply, mode2_colR, hm.1, hm.2]

theorem Mn2sq_rowR (k : Fin 24) : (Mn2 * Mn2) 16 k =
    (if k = 16 then (5 : ℂ) else 0) + (if k = 17 then 4 * Complex.I else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (16 : Fin 24) (17 : Fin 24) (by decide)]
  · simp only [Mn2_rowR, Mn2_rowP]
    rcases eq_or_ne k 16 with rfl | h1
    · simp; apply Complex.ext <;> simp <;> ring
    rcases eq_or_ne k 17 with rfl | h2
    · simp; try ring
    · simp [h1, h2]
  · intro m hm
    simp [Mn2_rowR, hm.1, hm.2]

noncomputable def rr (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 16 then (p h)⁻¹ * (4 + (1 + a h) ^ 2) +
      (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * 2 + (s h) ^ 2 * h ^ 2 * 8 + h ^ 4 * 16) +
      1 / (4 * h ^ 2) + 4 - h ^ 2 / p h * 5 else 0) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * ((if k = 9 then (-2 : ℝ) else 0) + (if k = 14 then (-2 : ℝ) else 0)) + ((s h) ^ 2 * h ^ 2) * ((if k = 9 then (-8 : ℝ) else 0)) +
      (s h * h ^ 3) * ((if k = 0 then (16 / 3 : ℝ) else 0)) + h ^ 4 * (0))

noncomputable def ri (h : ℝ) (k : Fin 24) : ℝ :=
  if k = 17 then (p h)⁻¹ * (4 * (1 + a h)) + 2 - h ^ 2 / p h * 4 else 0

theorem resid_rowR (h : ℝ) (k : Fin 24) :
    resid h 16 k = ((rr h k : ℝ) : ℂ) + ((ri h k : ℝ) : ℂ) * Complex.I := by
  simp only [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_rowR, Mn2_rowR, Mn2sq_rowR, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, rr, ri]
  rcases eq_or_ne k 16 with rfl | h1
  · simp; push_cast; ring
  rcases eq_or_ne k 17 with rfl | h2
  · simp; push_cast; ring
  · simp [h1, h2, Ne.symm h1]
    all_goals (split_ifs <;> push_cast <;> ring)

theorem realify_LL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 16) (Fin.castAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_LR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 16) (Fin.natAdd 24 k) = -ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 16) (Fin.castAdd 24 k) = ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 16) (Fin.natAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem clear_diag (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 16 = B557.pev [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((16 : Fin 24) = 0) by decide, show ¬((16 : Fin 24) = 9) by decide, show ¬((16 : Fin 24) = 14) by decide, if_false]
  unfold a
  rw [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 17 = B557.pev [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] z := by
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

theorem clear_off (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (c : ℝ) (k : Fin 24) (hk1 : k ≠ 16)
    (hc : c = (if k = 0 then (16 / 3 : ℝ) else 0))
    (e : ℝ) (he : e = 0)
    (f : ℝ) (hf : f = (if k = 9 then (-2 : ℝ) else 0) + (if k = 14 then (-2 : ℝ) else 0))
    (g : ℝ) (hg : g = (if k = 9 then (-8 : ℝ) else 0)) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      lam z * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ *
        ((s (2 * z / (1 + z ^ 2))) ^ 4 * f + ((s (2 * z / (1 + z ^ 2))) ^ 2 * (2 * z / (1 + z ^ 2)) ^ 2) * g +
          (s (2 * z / (1 + z ^ 2)) * (2 * z / (1 + z ^ 2)) ^ 3) * c +
          (2 * z / (1 + z ^ 2)) ^ 4 * e) := by
  simp only [rr, hk1, if_false, zero_add, hc, he, hf, hg]
  ring

theorem clear_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 0 = B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 (16 / 3 : ℝ) 0 (by decide) (by simp) 0 (by simp) 0 (by simp) 0 (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 9 = B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 0 9 (by decide) (by simp) 0 (by simp) (-2 : ℝ) (by simp) (-8 : ℝ) (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 14 = B557.pev [-72, 0, 288, 0, -288, 0, -288, 0, 720, 0, -288, 0, -288, 0, 288, 0, -72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 0 14 (by decide) (by simp) 0 (by simp) (-2 : ℝ) (by simp) 0 (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_row (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      (if k = 16 then B557.pev [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] z else 0) +
      (if k = 0 then B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z else 0) +
      (if k = 9 then B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z else 0) +
      (if k = 14 then B557.pev [-72, 0, 288, 0, -288, 0, -288, 0, 720, 0, -288, 0, -288, 0, 288, 0, -72] z else 0) := by
  rcases eq_or_ne k 16 with rfl | h16
  · rw [clear_diag z hz0 hz1]; simp
  rcases eq_or_ne k 0 with rfl | h0
  · rw [clear_0 z hz0 hz1]; simp
  rcases eq_or_ne k 9 with rfl | h9
  · rw [clear_9 z hz0 hz1]; simp
  rcases eq_or_ne k 14 with rfl | h14
  · rw [clear_14 z hz0 hz1]; simp
  simp [rr, h16, h0, h9, h14]

theorem clear_row_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * ri (2 * z / (1 + z ^ 2)) k = (if k = 17 then B557.pev [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] z else 0) := by
  rcases eq_or_ne k 17 with rfl | h2
  · rw [clear_im z hz0 hz1]; simp
  simp [ri, h2]

theorem qg16_0 : B557.pget B074.Q_n2g0 3 0 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by
  decide +kernel

theorem qg16_1 : B557.pget B074.Q_n2g0 3 1 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by
  decide +kernel

theorem qg16_2 : B557.pget B074.Q_n2g0 3 2 = [-72, 0, 288, 0, -288, 0, -288, 0, 720, 0, -288, 0, -288, 0, 288, 0, -72] := by
  decide +kernel

theorem qg16_3 : B557.pget B074.Q_n2g0 3 3 = [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] := by
  decide +kernel

theorem qg16_4 : B557.pget B074.Q_n2g0 3 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg16_5 : B557.pget B074.Q_n2g0 3 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg16_6 : B557.pget B074.Q_n2g0 3 6 = [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] := by
  decide +kernel

theorem qg16_7 : B557.pget B074.Q_n2g0 3 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg40_0 : B557.pget B074.Q_n2g3 7 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg40_1 : B557.pget B074.Q_n2g3 7 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg40_2 : B557.pget B074.Q_n2g3 7 2 = [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] := by
  decide +kernel

theorem qg40_3 : B557.pget B074.Q_n2g3 7 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg40_4 : B557.pget B074.Q_n2g3 7 4 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by
  decide +kernel

theorem qg40_5 : B557.pget B074.Q_n2g3 7 5 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by
  decide +kernel

theorem qg40_6 : B557.pget B074.Q_n2g3 7 6 = [-72, 0, 288, 0, -288, 0, -288, 0, 720, 0, -288, 0, -288, 0, 288, 0, -72] := by
  decide +kernel

theorem qg40_7 : B557.pget B074.Q_n2g3 7 7 = [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] := by
  decide +kernel

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 16) (Fin.castAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg16_0, qg16_1, qg16_2, qg16_3, qg16_4, qg16_5, qg16_6, qg16_7] <;> ring

theorem quad_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 16) (Fin.natAdd 24 k) = -(lam z * ri (2 * z / (1 + z ^ 2)) k) := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg16_0, qg16_1, qg16_2, qg16_3, qg16_4, qg16_5, qg16_6, qg16_7] <;> ring

theorem quad_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 16) (Fin.castAdd 24 k) = lam z * ri (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg40_0, qg40_1, qg40_2, qg40_3, qg40_4, qg40_5, qg40_6, qg40_7] <;> ring

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 16) (Fin.natAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg40_0, qg40_1, qg40_2, qg40_3, qg40_4, qg40_5, qg40_6, qg40_7] <;> ring

end R16


theorem literal_low074_mode_2_row_16
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 16 ∨ i.val = 40) :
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
  · obtain rfl : i = Fin.castAdd 24 (16 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R16.realify_LL]; exact R16.quad_LL z hz0 hz1 k
    | right k => rw [R16.realify_LR, mul_neg]; exact R16.quad_LR z hz0 hz1 k
  · obtain rfl : i = Fin.natAdd 24 (16 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R16.realify_RL]; exact R16.quad_RL z hz0 hz1 k
    | right k => rw [R16.realify_RR]; exact R16.quad_RR z hz0 hz1 k


namespace R17


theorem L_row_R (k : Fin 24) : L 17 k = if k = 16 then (1 : ℝ) else 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_P (k : Fin 24) : L 16 k = if k = 17 then (-1 : ℝ) else 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row_R (k : Fin 24) : G 17 k = if k = 16 then (1 : ℝ) else 0 := by
  have h0 : KWCPhys363.j (slot 17) (slot k) = 0 := j_row_five _
  simp [G, kr, h0, L_row_R]

theorem G_row_P (k : Fin 24) : G 16 k = if k = 17 then (-1 : ℝ) else 0 := by
  have h0 : KWCPhys363.j (slot 16) (slot k) = 0 := j_row_five _
  simp [G, kr, h0, L_row_P]

theorem G_col_R (k : Fin 24) : G k 17 = if k = 16 then (-1 : ℝ) else 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.G_skew 17) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, G_row_R] at ht
  rw [ht]; split_ifs <;> norm_num

theorem L_col_R (k : Fin 24) : L k 17 = if k = 16 then (-1 : ℝ) else 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.L_skew 17) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, L_row_R] at ht
  rw [ht]; split_ifs <;> norm_num

theorem base_L_0 (k : Fin 24) : L 0 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_14 (k : Fin 24) : L 14 k = (if k = 13 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_23 (k : Fin 24) : L 23 k = (if k = 22 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_13 (k : Fin 24) : T 13 k = (if k = 17 then (1 : ℝ) else 0) + (if k = 18 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_17 (k : Fin 24) : T 17 k = (if k = 13 then (1 : ℝ) else 0) + (if k = 18 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_18 (k : Fin 24) : T 18 k = (if k = 13 then (1 : ℝ) else 0) + (if k = 17 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_8 (k : Fin 24) : Tt 8 k = (if k = 22 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_13 (k : Fin 24) : Tt 13 k = (if k = 17 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_17 (k : Fin 24) : Tt 17 k = (if k = 13 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_18 (k : Fin 24) : Tt 18 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_8 (k : Fin 24) : Tx 8 k = (if k = 3 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_17 (k : Fin 24) : Tx 17 k = (if k = 18 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_22 (k : Fin 24) : Tx 22 k = (if k = 3 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_23 (k : Fin 24) : Tx 23 k = (if k = 0 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_17 (k : Fin 24) : X 17 k = (if k = 8 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_8 (k : Fin 24) : Y 8 k = (if k = 14 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_17 (k : Fin 24) : Y 17 k = (if k = 23 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 17 k =
    (if k = 13 then (2 : ℝ) else 0) + (if k = 17 then (2 : ℝ) else 0) + (if k = 18 then (2 : ℝ) else 0) := by
  simp [C4, Matrix.mul_apply, base_L_0, base_L_14, base_L_23, base_T_13, base_T_17, base_T_18, base_Tt_8, base_Tt_13, base_Tt_17, base_Tt_18, base_Tx_8, base_Tx_17, base_Tx_22, base_Tx_23, base_X_17, base_Y_8, base_Y_17,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c2_row (k : Fin 24) : C2 17 k =
    (if k = 17 then (8 : ℝ) else 0) + (if k = 18 then (8 : ℝ) else 0) := by
  simp [C2, Matrix.mul_apply, base_L_0, base_L_14, base_L_23, base_T_13, base_T_17, base_T_18, base_Tt_8, base_Tt_13, base_Tt_17, base_Tt_18, base_Tx_8, base_Tx_17, base_Tx_22, base_Tx_23, base_X_17, base_Y_8, base_Y_17,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c1_row (k : Fin 24) : C1 17 k =
    (if k = 3 then (16 / 3 : ℝ) else 0) := by
  simp [C1, Matrix.mul_apply, base_L_0, base_L_14, base_L_23, base_T_13, base_T_17, base_T_18, base_Tt_8, base_Tt_13, base_Tt_17, base_Tt_18, base_Tx_8, base_Tx_17, base_Tx_22, base_Tx_23, base_X_17, base_Y_8, base_Y_17,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c0_row (k : Fin 24) : C0 17 k =
    (if k = 17 then (16 : ℝ) else 0) := by
  simp [C0, Matrix.mul_apply, base_L_0, base_L_14, base_L_23, base_T_13, base_T_17, base_T_18, base_Tt_8, base_Tt_13, base_Tt_17, base_Tt_18, base_Tx_8, base_Tx_17, base_Tx_22, base_Tx_23, base_X_17, base_Y_8, base_Y_17,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem litN_row (h r : ℝ) (k : Fin 24) :
    ZPN209.litN h r 17 k =
      (r ^ 4 * 2 + r ^ 2 * h ^ 2 * 8 + h ^ 4 * 16) * (if k = 17 then (1 : ℝ) else 0) +
      r ^ 4 * ((if k = 13 then (2 : ℝ) else 0) + (if k = 18 then (2 : ℝ) else 0)) + (r ^ 2 * h ^ 2) * ((if k = 18 then (8 : ℝ) else 0)) +
      (r * h ^ 3) * ((if k = 3 then (16 / 3 : ℝ) else 0)) +
      h ^ 4 * (0) := by
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    c4_row, c2_row, c1_row, c0_row]
  split_ifs <;> ring

theorem mode2_rowR (v : ℝ) (k : Fin 24) : mode2 v 17 k =
    (if k = 17 then Complex.I * 2 else 0) + (if k = 16 then (((1 + v) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 17 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R]
  rcases eq_or_ne k 16 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R]; try ring
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem mode2_rowP (v : ℝ) (k : Fin 24) : mode2 v 16 k =
    (if k = 16 then Complex.I * 2 else 0) + (if k = 17 then (((-(1 + v)) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 16 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P]
  rcases eq_or_ne k 17 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P]; try ring
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem mode2_colR (v : ℝ) (m : Fin 24) : mode2 v m 17 =
    (if m = 17 then Complex.I * 2 else 0) + (if m = 16 then (((-(1 + v)) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne m 17 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R]
  rcases eq_or_ne m 16 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R]; try ring
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R, h1, h2,
      Matrix.one_apply]

theorem Mn2_rowR (k : Fin 24) : Mn2 17 k =
    (if k = 17 then (2 : ℂ) else 0) + (if k = 16 then -Complex.I else 0) := by
  rcases eq_or_ne k 17 with rfl | h1
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_R]
  rcases eq_or_ne k 16 with rfl | h2
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_R]
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_R, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem Mn2_rowP (k : Fin 24) : Mn2 16 k =
    (if k = 16 then (2 : ℂ) else 0) + (if k = 17 then Complex.I else 0) := by
  rcases eq_or_ne k 16 with rfl | h1
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_P]
  rcases eq_or_ne k 17 with rfl | h2
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_P]
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_P, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem gram_rowR (v : ℝ) (k : Fin 24) :
    ((mode2 v).conjTranspose * mode2 v) 17 k =
      (if k = 17 then ((4 + (1 + v) ^ 2 : ℝ) : ℂ) else 0) +
      (if k = 16 then ((-4 * (1 + v) : ℝ) : ℂ) * Complex.I else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (17 : Fin 24) (16 : Fin 24) (by decide)]
  · simp only [Matrix.conjTranspose_apply, mode2_colR, mode2_rowR, mode2_rowP]
    rcases eq_or_ne k 17 with rfl | h1
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    rcases eq_or_ne k 16 with rfl | h2
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    · simp [h1, h2]
  · intro m hm
    simp [Matrix.conjTranspose_apply, mode2_colR, hm.1, hm.2]

theorem Mn2sq_rowR (k : Fin 24) : (Mn2 * Mn2) 17 k =
    (if k = 17 then (5 : ℂ) else 0) + (if k = 16 then -(4 * Complex.I) else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (17 : Fin 24) (16 : Fin 24) (by decide)]
  · simp only [Mn2_rowR, Mn2_rowP]
    rcases eq_or_ne k 17 with rfl | h1
    · simp; apply Complex.ext <;> simp <;> ring
    rcases eq_or_ne k 16 with rfl | h2
    · simp; try ring
    · simp [h1, h2]
  · intro m hm
    simp [Mn2_rowR, hm.1, hm.2]

noncomputable def rr (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 17 then (p h)⁻¹ * (4 + (1 + a h) ^ 2) +
      (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * 2 + (s h) ^ 2 * h ^ 2 * 8 + h ^ 4 * 16) +
      1 / (4 * h ^ 2) + 4 - h ^ 2 / p h * 5 else 0) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * ((if k = 13 then (2 : ℝ) else 0) + (if k = 18 then (2 : ℝ) else 0)) + ((s h) ^ 2 * h ^ 2) * ((if k = 18 then (8 : ℝ) else 0)) +
      (s h * h ^ 3) * ((if k = 3 then (16 / 3 : ℝ) else 0)) + h ^ 4 * (0))

noncomputable def ri (h : ℝ) (k : Fin 24) : ℝ :=
  if k = 16 then (p h)⁻¹ * (-4 * (1 + a h)) - 2 + h ^ 2 / p h * 4 else 0

theorem resid_rowR (h : ℝ) (k : Fin 24) :
    resid h 17 k = ((rr h k : ℝ) : ℂ) + ((ri h k : ℝ) : ℂ) * Complex.I := by
  simp only [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_rowR, Mn2_rowR, Mn2sq_rowR, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, rr, ri]
  rcases eq_or_ne k 17 with rfl | h1
  · simp; push_cast; ring
  rcases eq_or_ne k 16 with rfl | h2
  · simp; push_cast; ring
  · simp [h1, h2, Ne.symm h1]
    all_goals (split_ifs <;> push_cast <;> ring)

theorem realify_LL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 17) (Fin.castAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_LR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 17) (Fin.natAdd 24 k) = -ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 17) (Fin.castAdd 24 k) = ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 17) (Fin.natAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem clear_diag (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 17 = B557.pev [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((17 : Fin 24) = 3) by decide, show ¬((17 : Fin 24) = 13) by decide, show ¬((17 : Fin 24) = 18) by decide, if_false]
  unfold a
  rw [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 16 = B557.pev [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] z := by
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

theorem clear_off (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (c : ℝ) (k : Fin 24) (hk1 : k ≠ 17)
    (hc : c = (if k = 3 then (16 / 3 : ℝ) else 0))
    (e : ℝ) (he : e = 0)
    (f : ℝ) (hf : f = (if k = 13 then (2 : ℝ) else 0) + (if k = 18 then (2 : ℝ) else 0))
    (g : ℝ) (hg : g = (if k = 18 then (8 : ℝ) else 0)) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      lam z * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ *
        ((s (2 * z / (1 + z ^ 2))) ^ 4 * f + ((s (2 * z / (1 + z ^ 2))) ^ 2 * (2 * z / (1 + z ^ 2)) ^ 2) * g +
          (s (2 * z / (1 + z ^ 2)) * (2 * z / (1 + z ^ 2)) ^ 3) * c +
          (2 * z / (1 + z ^ 2)) ^ 4 * e) := by
  simp only [rr, hk1, if_false, zero_add, hc, he, hf, hg]
  ring

theorem clear_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 3 = B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 (16 / 3 : ℝ) 3 (by decide) (by simp) 0 (by simp) 0 (by simp) 0 (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 13 = B557.pev [72, 0, -288, 0, 288, 0, 288, 0, -720, 0, 288, 0, 288, 0, -288, 0, 72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 0 13 (by decide) (by simp) 0 (by simp) (2 : ℝ) (by simp) 0 (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 18 = B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 0 18 (by decide) (by simp) 0 (by simp) (2 : ℝ) (by simp) (8 : ℝ) (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_row (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      (if k = 17 then B557.pev [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] z else 0) +
      (if k = 3 then B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z else 0) +
      (if k = 13 then B557.pev [72, 0, -288, 0, 288, 0, 288, 0, -720, 0, 288, 0, 288, 0, -288, 0, 72] z else 0) +
      (if k = 18 then B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z else 0) := by
  rcases eq_or_ne k 17 with rfl | h17
  · rw [clear_diag z hz0 hz1]; simp
  rcases eq_or_ne k 3 with rfl | h3
  · rw [clear_3 z hz0 hz1]; simp
  rcases eq_or_ne k 13 with rfl | h13
  · rw [clear_13 z hz0 hz1]; simp
  rcases eq_or_ne k 18 with rfl | h18
  · rw [clear_18 z hz0 hz1]; simp
  simp [rr, h17, h3, h13, h18]

theorem clear_row_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * ri (2 * z / (1 + z ^ 2)) k = (if k = 16 then B557.pev [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] z else 0) := by
  rcases eq_or_ne k 16 with rfl | h2
  · rw [clear_im z hz0 hz1]; simp
  simp [ri, h2]

theorem qg17_0 : B557.pget B074.Q_n2g3 2 0 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by
  decide +kernel

theorem qg17_1 : B557.pget B074.Q_n2g3 2 1 = [72, 0, -288, 0, 288, 0, 288, 0, -720, 0, 288, 0, 288, 0, -288, 0, 72] := by
  decide +kernel

theorem qg17_2 : B557.pget B074.Q_n2g3 2 2 = [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] := by
  decide +kernel

theorem qg17_3 : B557.pget B074.Q_n2g3 2 3 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by
  decide +kernel

theorem qg17_4 : B557.pget B074.Q_n2g3 2 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg17_5 : B557.pget B074.Q_n2g3 2 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg17_6 : B557.pget B074.Q_n2g3 2 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg17_7 : B557.pget B074.Q_n2g3 2 7 = [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] := by
  decide +kernel

theorem qg41_0 : B557.pget B074.Q_n2g0 6 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg41_1 : B557.pget B074.Q_n2g0 6 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg41_2 : B557.pget B074.Q_n2g0 6 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg41_3 : B557.pget B074.Q_n2g0 6 3 = [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] := by
  decide +kernel

theorem qg41_4 : B557.pget B074.Q_n2g0 6 4 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by
  decide +kernel

theorem qg41_5 : B557.pget B074.Q_n2g0 6 5 = [72, 0, -288, 0, 288, 0, 288, 0, -720, 0, 288, 0, 288, 0, -288, 0, 72] := by
  decide +kernel

theorem qg41_6 : B557.pget B074.Q_n2g0 6 6 = [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] := by
  decide +kernel

theorem qg41_7 : B557.pget B074.Q_n2g0 6 7 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by
  decide +kernel

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 17) (Fin.castAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg17_0, qg17_1, qg17_2, qg17_3, qg17_4, qg17_5, qg17_6, qg17_7] <;> ring

theorem quad_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 17) (Fin.natAdd 24 k) = -(lam z * ri (2 * z / (1 + z ^ 2)) k) := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg17_0, qg17_1, qg17_2, qg17_3, qg17_4, qg17_5, qg17_6, qg17_7] <;> ring

theorem quad_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 17) (Fin.castAdd 24 k) = lam z * ri (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg41_0, qg41_1, qg41_2, qg41_3, qg41_4, qg41_5, qg41_6, qg41_7] <;> ring

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 17) (Fin.natAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg41_0, qg41_1, qg41_2, qg41_3, qg41_4, qg41_5, qg41_6, qg41_7] <;> ring

end R17


theorem literal_low074_mode_2_row_17
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 17 ∨ i.val = 41) :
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
  · obtain rfl : i = Fin.castAdd 24 (17 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R17.realify_LL]; exact R17.quad_LL z hz0 hz1 k
    | right k => rw [R17.realify_LR, mul_neg]; exact R17.quad_LR z hz0 hz1 k
  · obtain rfl : i = Fin.natAdd 24 (17 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R17.realify_RL]; exact R17.quad_RL z hz0 hz1 k
    | right k => rw [R17.realify_RR]; exact R17.quad_RR z hz0 hz1 k


end CPhysLow074Mode2Rows16_17Clearing240
