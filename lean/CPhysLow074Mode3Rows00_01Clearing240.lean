import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows00_01Clearing240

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

theorem j_literal (k : Fin 8) : KWCPhys363.j 0 k = 0 := by
  fin_cases k
  · exact KWCPhysFrame007.j_entry0_0
  · exact KWCPhysFrame007.j_entry0_1
  · exact KWCPhysFrame007.j_entry0_2
  · exact KWCPhysFrame007.j_entry0_3
  · exact KWCPhysFrame007.j_entry0_4
  · exact KWCPhysFrame007.j_entry0_5
  · exact KWCPhysFrame007.j_entry0_6
  · exact KWCPhysFrame007.j_entry0_7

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




namespace R00


theorem L_row_R (k : Fin 24) : L 0 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row_R (k : Fin 24) : G 0 k = 0 := by
  have h0 : KWCPhys363.j (slot 0) (slot k) = 0 := j_literal _
  simp [G, kr, h0, L_row_R]

theorem G_col_R (k : Fin 24) : G k 0 = 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.G_skew 0) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, G_row_R] at ht
  rw [ht]; norm_num

theorem L_col_R (k : Fin 24) : L k 0 = 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.L_skew 0) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, L_row_R] at ht
  rw [ht]; norm_num

theorem base_L_3 (k : Fin 24) : L 3 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_13 (k : Fin 24) : L 13 k = (if k = 14 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_17 (k : Fin 24) : L 17 k = (if k = 16 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_18 (k : Fin 24) : L 18 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_0 (k : Fin 24) : T 0 k = (if k = 7 then (1 : ℝ) else 0) + (if k = 23 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_7 (k : Fin 24) : T 7 k = (if k = 0 then (1 : ℝ) else 0) + (if k = 23 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_23 (k : Fin 24) : T 23 k = (if k = 0 then (1 : ℝ) else 0) + (if k = 7 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_0 (k : Fin 24) : Tt 0 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_7 (k : Fin 24) : Tt 7 k = (if k = 23 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_9 (k : Fin 24) : Tt 9 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_23 (k : Fin 24) : Tt 23 k = (if k = 7 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_0 (k : Fin 24) : Tx 0 k = (if k = 7 then (1 : ℝ) else 0) + (if k = 23 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_9 (k : Fin 24) : Tx 9 k = (if k = 14 then (1 : ℝ) else 0) + (if k = 16 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_18 (k : Fin 24) : Tx 18 k = (if k = 13 then (1 : ℝ) else 0) + (if k = 17 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_0 (k : Fin 24) : X 0 k = (if k = 9 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_0 (k : Fin 24) : Y 0 k = (if k = 18 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_9 (k : Fin 24) : Y 9 k = (if k = 3 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 0 k =
    (if k = 0 then (2 : ℝ) else 0) := by
  simp [C4, Matrix.mul_apply, base_L_3, base_L_13, base_L_17, base_L_18, base_T_0, base_T_7, base_T_23, base_Tt_0, base_Tt_7, base_Tt_9, base_Tt_23, base_Tx_0, base_Tx_9, base_Tx_18, base_X_0, base_Y_0, base_Y_9,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c2_row (k : Fin 24) : C2 0 k =
    0 := by
  simp [C2, Matrix.mul_apply, base_L_3, base_L_13, base_L_17, base_L_18, base_T_0, base_T_7, base_T_23, base_Tt_0, base_Tt_7, base_Tt_9, base_Tt_23, base_Tx_0, base_Tx_9, base_Tx_18, base_X_0, base_Y_0, base_Y_9,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c1_row (k : Fin 24) : C1 0 k =
    (if k = 14 then (-(16 / 3 : ℝ)) else 0) + (if k = 16 then (16 / 3 : ℝ) else 0) := by
  simp [C1, Matrix.mul_apply, base_L_3, base_L_13, base_L_17, base_L_18, base_T_0, base_T_7, base_T_23, base_Tt_0, base_Tt_7, base_Tt_9, base_Tt_23, base_Tx_0, base_Tx_9, base_Tx_18, base_X_0, base_Y_0, base_Y_9,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c0_row (k : Fin 24) : C0 0 k =
    0 := by
  simp [C0, Matrix.mul_apply, base_L_3, base_L_13, base_L_17, base_L_18, base_T_0, base_T_7, base_T_23, base_Tt_0, base_Tt_7, base_Tt_9, base_Tt_23, base_Tx_0, base_Tx_9, base_Tx_18, base_X_0, base_Y_0, base_Y_9,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem litN_row (h r : ℝ) (k : Fin 24) :
    ZPN209.litN h r 0 k =
      r ^ 4 * ((if k = 0 then (2 : ℝ) else 0)) + (r ^ 2 * h ^ 2) * (0) +
      (r * h ^ 3) * ((if k = 14 then (-(16 / 3 : ℝ)) else 0) + (if k = 16 then (16 / 3 : ℝ) else 0)) +
      h ^ 4 * (0) := by
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    c4_row, c2_row, c1_row, c0_row]

theorem mode3_rowR (v : ℝ) (k : Fin 24) : mode3 v 0 k =
    if k = 0 then Complex.I * 3 else 0 := by
  rcases eq_or_ne k 0 with rfl | h1
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R]
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R, h1, Matrix.one_apply, Ne.symm h1]

theorem mode3_colR (v : ℝ) (m : Fin 24) : mode3 v m 0 =
    if m = 0 then Complex.I * 3 else 0 := by
  rcases eq_or_ne m 0 with rfl | h1
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R]
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R, h1, Matrix.one_apply]

theorem Mn3_rowR (k : Fin 24) : Mn3 0 k = if k = 0 then (3 : ℂ) else 0 := by
  rcases eq_or_ne k 0 with rfl | h1
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_R]
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_R, h1, Matrix.one_apply, Ne.symm h1]

theorem gram_rowR (v : ℝ) (k : Fin 24) :
    ((mode3 v).conjTranspose * mode3 v) 0 k = if k = 0 then (9 : ℂ) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 24)]
  · simp only [Matrix.conjTranspose_apply, mode3_colR, mode3_rowR]
    rcases eq_or_ne k 0 with rfl | h1
    · simp; apply Complex.ext <;> simp <;> ring
    · simp [h1]
  · intro m _ hm
    simp [Matrix.conjTranspose_apply, mode3_colR, hm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem Mn3sq_rowR (k : Fin 24) : (Mn3 * Mn3) 0 k = if k = 0 then (9 : ℂ) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 24)]
  · simp only [Mn3_rowR]
    rcases eq_or_ne k 0 with rfl | h1
    · simp; norm_num
    · simp [h1]
  · intro m _ hm
    simp [Mn3_rowR, hm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

noncomputable def rr (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 0 then (p h)⁻¹ * 9 + 1 / (4 * h ^ 2) + 6 - h ^ 2 / p h * 9 else 0) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * ((if k = 0 then (2 : ℝ) else 0)) + ((s h) ^ 2 * h ^ 2) * (0) +
    (s h * h ^ 3) * ((if k = 14 then (-(16 / 3 : ℝ)) else 0) + (if k = 16 then (16 / 3 : ℝ) else 0)) + h ^ 4 * (0))

theorem resid_rowR (h : ℝ) (k : Fin 24) :
    resid h 0 k = ((rr h k : ℝ) : ℂ) := by
  simp only [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_rowR, Mn3_rowR, Mn3sq_rowR, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, rr]
  rcases eq_or_ne k 0 with rfl | h1
  · simp; push_cast; ring
  · simp [h1, Ne.symm h1]
    all_goals (split_ifs <;> push_cast <;> ring)

theorem realify_LL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 0) (Fin.castAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_LR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 0) (Fin.natAdd 24 k) = 0 := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 0) (Fin.castAdd 24 k) = 0 := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 0) (Fin.natAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem clear_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 0 = B557.pev [81, 0, 1932, 0, 10468, 0, 1908, 0, -28778, 0, 1908, 0, 10468, 0, 1932, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((0 : Fin 24) = 14) by decide, show ¬((0 : Fin 24) = 16) by decide, if_false]
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 14 = B557.pev [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((14 : Fin 24) = 0) by decide, show ¬((14 : Fin 24) = 16) by decide, if_false]
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 16 = B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((16 : Fin 24) = 0) by decide, show ¬((16 : Fin 24) = 14) by decide, if_false]
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_row (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      (if k = 0 then B557.pev [81, 0, 1932, 0, 10468, 0, 1908, 0, -28778, 0, 1908, 0, 10468, 0, 1932, 0, 81] z else 0) +
      (if k = 14 then B557.pev [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] z else 0) +
      (if k = 16 then B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z else 0) := by
  rcases eq_or_ne k 0 with rfl | h0
  · rw [clear_0 z hz0 hz1]; simp
  rcases eq_or_ne k 14 with rfl | h14
  · rw [clear_14 z hz0 hz1]; simp
  rcases eq_or_ne k 16 with rfl | h16
  · rw [clear_16 z hz0 hz1]; simp
  simp [rr, h0, h14, h16]

theorem qg0_0 : B557.pget B074.Q_n3g0 0 0 = [81, 0, 1932, 0, 10468, 0, 1908, 0, -28778, 0, 1908, 0, 10468, 0, 1932, 0, 81] := by
  decide +kernel

theorem qg0_1 : B557.pget B074.Q_n3g0 0 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg0_2 : B557.pget B074.Q_n3g0 0 2 = [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] := by
  decide +kernel

theorem qg0_3 : B557.pget B074.Q_n3g0 0 3 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by
  decide +kernel

theorem qg0_4 : B557.pget B074.Q_n3g0 0 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg0_5 : B557.pget B074.Q_n3g0 0 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg0_6 : B557.pget B074.Q_n3g0 0 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg0_7 : B557.pget B074.Q_n3g0 0 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg24_0 : B557.pget B074.Q_n3g3 4 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg24_1 : B557.pget B074.Q_n3g3 4 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg24_2 : B557.pget B074.Q_n3g3 4 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg24_3 : B557.pget B074.Q_n3g3 4 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg24_4 : B557.pget B074.Q_n3g3 4 4 = [81, 0, 1932, 0, 10468, 0, 1908, 0, -28778, 0, 1908, 0, 10468, 0, 1932, 0, 81] := by
  decide +kernel

theorem qg24_5 : B557.pget B074.Q_n3g3 4 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg24_6 : B557.pget B074.Q_n3g3 4 6 = [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] := by
  decide +kernel

theorem qg24_7 : B557.pget B074.Q_n3g3 4 7 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by
  decide +kernel

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 0) (Fin.castAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg0_0, qg0_1, qg0_2, qg0_3, qg0_4, qg0_5, qg0_6, qg0_7] <;> ring

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 0) (Fin.natAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg24_0, qg24_1, qg24_2, qg24_3, qg24_4, qg24_5, qg24_6, qg24_7] <;> ring

theorem quad_LR (z : ℝ) (k : Fin 24) :
    qmat z (Fin.castAdd 24 0) (Fin.natAdd 24 k) = 0 := by
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, B557.pev, qg0_0, qg0_1, qg0_2, qg0_3, qg0_4, qg0_5, qg0_6, qg0_7]

theorem quad_RL (z : ℝ) (k : Fin 24) :
    qmat z (Fin.natAdd 24 0) (Fin.castAdd 24 k) = 0 := by
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, B557.pev, qg24_0, qg24_1, qg24_2, qg24_3, qg24_4, qg24_5, qg24_6, qg24_7]

end R00


theorem literal_low074_mode_3_row_00
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 0 ∨ i.val = 24) :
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
  · obtain rfl : i = Fin.castAdd 24 (0 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R00.realify_LL]; exact R00.quad_LL z hz0 hz1 k
    | right k => rw [R00.realify_LR, mul_zero]; exact R00.quad_LR z k
  · obtain rfl : i = Fin.natAdd 24 (0 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R00.realify_RL, mul_zero]; exact R00.quad_RL z k
    | right k => rw [R00.realify_RR]; exact R00.quad_RR z hz0 hz1 k


namespace R01


theorem L_row_R (k : Fin 24) : L 1 k = if k = 2 then (-1 : ℝ) else 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_P (k : Fin 24) : L 2 k = if k = 1 then (1 : ℝ) else 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row_R (k : Fin 24) : G 1 k = if k = 2 then (-1 : ℝ) else 0 := by
  have h0 : KWCPhys363.j (slot 1) (slot k) = 0 := j_literal _
  simp [G, kr, h0, L_row_R]

theorem G_row_P (k : Fin 24) : G 2 k = if k = 1 then (1 : ℝ) else 0 := by
  have h0 : KWCPhys363.j (slot 2) (slot k) = 0 := j_literal _
  simp [G, kr, h0, L_row_P]

theorem G_col_R (k : Fin 24) : G k 1 = if k = 2 then (1 : ℝ) else 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.G_skew 1) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, G_row_R] at ht
  rw [ht]; split_ifs <;> norm_num

theorem L_col_R (k : Fin 24) : L k 1 = if k = 2 then (1 : ℝ) else 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.L_skew 1) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, L_row_R] at ht
  rw [ht]; split_ifs <;> norm_num

theorem base_L_4 (k : Fin 24) : L 4 k = (if k = 5 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_12 (k : Fin 24) : L 12 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_19 (k : Fin 24) : L 19 k = (if k = 20 then (-1 : ℝ) else 0) := by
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

theorem base_Tt_10 (k : Fin 24) : Tt 10 k = (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_1 (k : Fin 24) : Tx 1 k = (if k = 6 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_10 (k : Fin 24) : Tx 10 k = (if k = 15 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_19 (k : Fin 24) : Tx 19 k = (if k = 12 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_20 (k : Fin 24) : Tx 20 k = (if k = 15 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_1 (k : Fin 24) : X 1 k = (if k = 10 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_1 (k : Fin 24) : Y 1 k = (if k = 19 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_10 (k : Fin 24) : Y 10 k = (if k = 4 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 1 k =
    (if k = 1 then (2 : ℝ) else 0) := by
  simp [C4, Matrix.mul_apply, base_L_4, base_L_12, base_L_19, base_T_1, base_T_5, base_T_6, base_Tt_1, base_Tt_5, base_Tt_6, base_Tt_10, base_Tx_1, base_Tx_10, base_Tx_19, base_Tx_20, base_X_1, base_Y_1, base_Y_10,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c2_row (k : Fin 24) : C2 1 k =
    (if k = 1 then (8 : ℝ) else 0) := by
  simp [C2, Matrix.mul_apply, base_L_4, base_L_12, base_L_19, base_T_1, base_T_5, base_T_6, base_Tt_1, base_Tt_5, base_Tt_6, base_Tt_10, base_Tx_1, base_Tx_10, base_Tx_19, base_Tx_20, base_X_1, base_Y_1, base_Y_10,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c1_row (k : Fin 24) : C1 1 k =
    (if k = 15 then (-(16 / 3 : ℝ)) else 0) + (if k = 20 then (-(32 / 3 : ℝ)) else 0) := by
  simp [C1, Matrix.mul_apply, base_L_4, base_L_12, base_L_19, base_T_1, base_T_5, base_T_6, base_Tt_1, base_Tt_5, base_Tt_6, base_Tt_10, base_Tx_1, base_Tx_10, base_Tx_19, base_Tx_20, base_X_1, base_Y_1, base_Y_10,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c0_row (k : Fin 24) : C0 1 k =
    (if k = 1 then (16 : ℝ) else 0) + (if k = 5 then (-(32 / 3 : ℝ)) else 0) := by
  simp [C0, Matrix.mul_apply, base_L_4, base_L_12, base_L_19, base_T_1, base_T_5, base_T_6, base_Tt_1, base_Tt_5, base_Tt_6, base_Tt_10, base_Tx_1, base_Tx_10, base_Tx_19, base_Tx_20, base_X_1, base_Y_1, base_Y_10,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem litN_row (h r : ℝ) (k : Fin 24) :
    ZPN209.litN h r 1 k =
      r ^ 4 * ((if k = 1 then (2 : ℝ) else 0)) + (r ^ 2 * h ^ 2) * ((if k = 1 then (8 : ℝ) else 0)) +
      (r * h ^ 3) * ((if k = 15 then (-(16 / 3 : ℝ)) else 0) + (if k = 20 then (-(32 / 3 : ℝ)) else 0)) +
      h ^ 4 * ((if k = 1 then (16 : ℝ) else 0) + (if k = 5 then (-(32 / 3 : ℝ)) else 0)) := by
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    c4_row, c2_row, c1_row, c0_row]

theorem mode3_rowR (v : ℝ) (k : Fin 24) : mode3 v 1 k =
    (if k = 1 then Complex.I * 3 else 0) + (if k = 2 then (((-(1 + v)) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 1 with rfl | h1
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R]
  rcases eq_or_ne k 2 with rfl | h2
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R]; try ring
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem mode3_rowP (v : ℝ) (k : Fin 24) : mode3 v 2 k =
    (if k = 2 then Complex.I * 3 else 0) + (if k = 1 then (((1 + v) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 2 with rfl | h1
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P]
  rcases eq_or_ne k 1 with rfl | h2
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P]; try ring
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem mode3_colR (v : ℝ) (m : Fin 24) : mode3 v m 1 =
    (if m = 1 then Complex.I * 3 else 0) + (if m = 2 then (((1 + v) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne m 1 with rfl | h1
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R]
  rcases eq_or_ne m 2 with rfl | h2
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R]; try ring
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R, h1, h2,
      Matrix.one_apply]

theorem Mn3_rowR (k : Fin 24) : Mn3 1 k =
    (if k = 1 then (3 : ℂ) else 0) + (if k = 2 then Complex.I else 0) := by
  rcases eq_or_ne k 1 with rfl | h1
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_R]
  rcases eq_or_ne k 2 with rfl | h2
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_R]
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_R, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem Mn3_rowP (k : Fin 24) : Mn3 2 k =
    (if k = 2 then (3 : ℂ) else 0) + (if k = 1 then -Complex.I else 0) := by
  rcases eq_or_ne k 2 with rfl | h1
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_P]
  rcases eq_or_ne k 1 with rfl | h2
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_P]
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_P, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem gram_rowR (v : ℝ) (k : Fin 24) :
    ((mode3 v).conjTranspose * mode3 v) 1 k =
      (if k = 1 then ((9 + (1 + v) ^ 2 : ℝ) : ℂ) else 0) +
      (if k = 2 then ((6 * (1 + v) : ℝ) : ℂ) * Complex.I else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (1 : Fin 24) (2 : Fin 24) (by decide)]
  · simp only [Matrix.conjTranspose_apply, mode3_colR, mode3_rowR, mode3_rowP]
    rcases eq_or_ne k 1 with rfl | h1
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    rcases eq_or_ne k 2 with rfl | h2
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    · simp [h1, h2]
  · intro m hm
    simp [Matrix.conjTranspose_apply, mode3_colR, hm.1, hm.2]

theorem Mn3sq_rowR (k : Fin 24) : (Mn3 * Mn3) 1 k =
    (if k = 1 then (10 : ℂ) else 0) + (if k = 2 then 6 * Complex.I else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (1 : Fin 24) (2 : Fin 24) (by decide)]
  · simp only [Mn3_rowR, Mn3_rowP]
    rcases eq_or_ne k 1 with rfl | h1
    · simp; apply Complex.ext <;> simp <;> ring
    rcases eq_or_ne k 2 with rfl | h2
    · simp; try ring
    · simp [h1, h2]
  · intro m hm
    simp [Mn3_rowR, hm.1, hm.2]

noncomputable def rr (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 1 then (p h)⁻¹ * (9 + (1 + a h) ^ 2) + 1 / (4 * h ^ 2) + 6 - h ^ 2 / p h * 10 else 0) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * ((if k = 1 then (2 : ℝ) else 0)) + ((s h) ^ 2 * h ^ 2) * ((if k = 1 then (8 : ℝ) else 0)) +
    (s h * h ^ 3) * ((if k = 15 then (-(16 / 3 : ℝ)) else 0) + (if k = 20 then (-(32 / 3 : ℝ)) else 0)) + h ^ 4 * ((if k = 1 then (16 : ℝ) else 0) + (if k = 5 then (-(32 / 3 : ℝ)) else 0)))

noncomputable def ri (h : ℝ) (k : Fin 24) : ℝ :=
  if k = 2 then (p h)⁻¹ * (6 * (1 + a h)) + 2 - h ^ 2 / p h * 6 else 0

theorem resid_rowR (h : ℝ) (k : Fin 24) :
    resid h 1 k = ((rr h k : ℝ) : ℂ) + ((ri h k : ℝ) : ℂ) * Complex.I := by
  simp only [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_rowR, Mn3_rowR, Mn3sq_rowR, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, rr, ri]
  rcases eq_or_ne k 1 with rfl | h1
  · simp; push_cast; ring
  rcases eq_or_ne k 2 with rfl | h2
  · simp; push_cast; ring
  · simp [h1, h2, Ne.symm h1]
    all_goals (split_ifs <;> push_cast <;> ring)

theorem realify_LL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 1) (Fin.castAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_LR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 1) (Fin.natAdd 24 k) = -ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 1) (Fin.castAdd 24 k) = ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 1) (Fin.natAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem clear_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 1 = B557.pev [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((1 : Fin 24) = 5) by decide, show ¬((1 : Fin 24) = 15) by decide, show ¬((1 : Fin 24) = 20) by decide, if_false]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 5 = B557.pev [0, 0, 0, 0, -6144, 0, 0, 0, 12288, 0, 0, 0, -6144, 0, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((5 : Fin 24) = 1) by decide, show ¬((5 : Fin 24) = 15) by decide, show ¬((5 : Fin 24) = 20) by decide, if_false]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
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
  simp only [rr, if_true, show ¬((15 : Fin 24) = 1) by decide, show ¬((15 : Fin 24) = 5) by decide, show ¬((15 : Fin 24) = 20) by decide, if_false]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 20 = B557.pev [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((20 : Fin 24) = 1) by decide, show ¬((20 : Fin 24) = 5) by decide, show ¬((20 : Fin 24) = 15) by decide, if_false]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 2 = B557.pev [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] z := by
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

theorem clear_row (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      (if k = 1 then B557.pev [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] z else 0) +
      (if k = 5 then B557.pev [0, 0, 0, 0, -6144, 0, 0, 0, 12288, 0, 0, 0, -6144, 0, 0, 0, 0] z else 0) +
      (if k = 15 then B557.pev [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] z else 0) +
      (if k = 20 then B557.pev [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] z else 0) := by
  rcases eq_or_ne k 1 with rfl | h1
  · rw [clear_1 z hz0 hz1]; simp
  rcases eq_or_ne k 5 with rfl | h5
  · rw [clear_5 z hz0 hz1]; simp
  rcases eq_or_ne k 15 with rfl | h15
  · rw [clear_15 z hz0 hz1]; simp
  rcases eq_or_ne k 20 with rfl | h20
  · rw [clear_20 z hz0 hz1]; simp
  simp [rr, h1, h5, h15, h20]

theorem clear_row_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * ri (2 * z / (1 + z ^ 2)) k = (if k = 2 then B557.pev [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] z else 0) := by
  rcases eq_or_ne k 2 with rfl | h2
  · rw [clear_im z hz0 hz1]; simp
  simp [ri, h2]

theorem qg1_0 : B557.pget B074.Q_n3g1 0 0 = [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] := by
  decide +kernel

theorem qg1_1 : B557.pget B074.Q_n3g1 0 1 = [0, 0, 0, 0, -6144, 0, 0, 0, 12288, 0, 0, 0, -6144, 0, 0, 0, 0] := by
  decide +kernel

theorem qg1_2 : B557.pget B074.Q_n3g1 0 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg1_3 : B557.pget B074.Q_n3g1 0 3 = [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] := by
  decide +kernel

theorem qg1_4 : B557.pget B074.Q_n3g1 0 4 = [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] := by
  decide +kernel

theorem qg1_5 : B557.pget B074.Q_n3g1 0 5 = [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] := by
  decide +kernel

theorem qg1_6 : B557.pget B074.Q_n3g1 0 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg1_7 : B557.pget B074.Q_n3g1 0 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg1_8 : B557.pget B074.Q_n3g1 0 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg1_9 : B557.pget B074.Q_n3g1 0 9 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg25_0 : B557.pget B074.Q_n3g2 5 0 = [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] := by
  decide +kernel

theorem qg25_1 : B557.pget B074.Q_n3g2 5 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg25_2 : B557.pget B074.Q_n3g2 5 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg25_3 : B557.pget B074.Q_n3g2 5 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg25_4 : B557.pget B074.Q_n3g2 5 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg25_5 : B557.pget B074.Q_n3g2 5 5 = [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] := by
  decide +kernel

theorem qg25_6 : B557.pget B074.Q_n3g2 5 6 = [0, 0, 0, 0, -6144, 0, 0, 0, 12288, 0, 0, 0, -6144, 0, 0, 0, 0] := by
  decide +kernel

theorem qg25_7 : B557.pget B074.Q_n3g2 5 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg25_8 : B557.pget B074.Q_n3g2 5 8 = [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] := by
  decide +kernel

theorem qg25_9 : B557.pget B074.Q_n3g2 5 9 = [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] := by
  decide +kernel

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 1) (Fin.castAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg1_0, qg1_1, qg1_2, qg1_3, qg1_4, qg1_5, qg1_6, qg1_7, qg1_8, qg1_9] <;> ring

theorem quad_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 1) (Fin.natAdd 24 k) = -(lam z * ri (2 * z / (1 + z ^ 2)) k) := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg1_0, qg1_1, qg1_2, qg1_3, qg1_4, qg1_5, qg1_6, qg1_7, qg1_8, qg1_9] <;> ring

theorem quad_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 1) (Fin.castAdd 24 k) = lam z * ri (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg25_0, qg25_1, qg25_2, qg25_3, qg25_4, qg25_5, qg25_6, qg25_7, qg25_8, qg25_9] <;> ring

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 1) (Fin.natAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg25_0, qg25_1, qg25_2, qg25_3, qg25_4, qg25_5, qg25_6, qg25_7, qg25_8, qg25_9] <;> ring

end R01


theorem literal_low074_mode_3_row_01
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 1 ∨ i.val = 25) :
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
  · obtain rfl : i = Fin.castAdd 24 (1 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R01.realify_LL]; exact R01.quad_LL z hz0 hz1 k
    | right k => rw [R01.realify_LR, mul_neg]; exact R01.quad_LR z hz0 hz1 k
  · obtain rfl : i = Fin.natAdd 24 (1 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R01.realify_RL]; exact R01.quad_RL z hz0 hz1 k
    | right k => rw [R01.realify_RR]; exact R01.quad_RR z hz0 hz1 k


end CPhysLow074Mode3Rows00_01Clearing240
