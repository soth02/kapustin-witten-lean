import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import K016Cert
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysTail016Rows00_01Clearing240

/-! Row pair 0/24 (ported from released S16R00 KW627 source, two tactic blocks repaired). -/
namespace Row00
open KWCPhysFrame007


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

theorem j_row_zero (k : Fin 8) : KWCPhys363.j 0 k = 0 := by
  fin_cases k <;>
    norm_num [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix,
      Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem L_row_zero (k : Fin 24) : L 0 k = 0 := by
  fin_cases k <;> norm_num [L, kr, slot, fibre, adT]
theorem G_row_zero (k : Fin 24) : G 0 k = 0 := by
  simp [G, kr, slot, fibre, j_row_zero, L_row_zero]
theorem G_col_zero (k : Fin 24) : G k 0 = 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.G_skew 0) k
  simpa [Matrix.transpose_apply, G_row_zero] using ht
theorem L_col_zero (k : Fin 24) : L k 0 = 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.L_skew 0) k
  simpa [Matrix.transpose_apply, L_row_zero] using ht

noncomputable def mode (v : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
    CPhysOutputHermitianSymmetries134.lift (G + v • L)
theorem mode_row (v : ℝ) (k : Fin 24) : mode v 0 k = if k = 0 then 4 * Complex.I else 0 := by
  simp [mode, CPhysOutputHermitianSymmetries134.lift, Matrix.one_apply,
    G_row_zero, L_row_zero, eq_comm]
theorem mode_col (v : ℝ) (k : Fin 24) : mode v k 0 = if k = 0 then 4 * Complex.I else 0 := by
  simp [mode, CPhysOutputHermitianSymmetries134.lift, Matrix.one_apply,
    G_col_zero, L_col_zero]
theorem gram_row (v : ℝ) (k : Fin 24) :
    ((mode v).conjTranspose * mode v) 0 k = if k = 0 then (16 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_col,
      apply_ite, ite_mul, mode_row, Complex.star_def] <;>
      norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im]
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_col,
      apply_ite, ite_mul, mode_row, Complex.star_def, hk]

theorem base_T_0 (k : Fin 24) : T 0 k = (if k = 7 then (1 : ℝ) else 0) + (if k = 23 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_7 (k : Fin 24) : T 7 k = (if k = 0 then (1 : ℝ) else 0) + (if k = 23 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_23 (k : Fin 24) : T 23 k = (if k = 0 then (1 : ℝ) else 0) + (if k = 7 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_0 (k : Fin 24) : Tx 0 k = (if k = 7 then (1 : ℝ) else 0) + (if k = 23 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_9 (k : Fin 24) : Tx 9 k = (if k = 14 then (1 : ℝ) else 0) + (if k = 16 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_18 (k : Fin 24) : Tx 18 k = (if k = 13 then (1 : ℝ) else 0) + (if k = 17 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_0 (k : Fin 24) : Tt 0 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_7 (k : Fin 24) : Tt 7 k = (if k = 23 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_23 (k : Fin 24) : Tt 23 k = (if k = 7 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_9 (k : Fin 24) : Tt 9 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_0 (k : Fin 24) : X 0 k = (if k = 9 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_0 (k : Fin 24) : Y 0 k = (if k = 18 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_9 (k : Fin 24) : Y 9 k = (if k = 3 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_3 (k : Fin 24) : L 3 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_13 (k : Fin 24) : L 13 k = (if k = 14 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_17 (k : Fin 24) : L 17 k = (if k = 16 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_18 (k : Fin 24) : L 18 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 0 k = if k = 0 then 2 else 0 := by
  simp [C4, Matrix.mul_apply, base_T_0, base_T_7, base_T_23,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)
theorem c2_row (k : Fin 24) : C2 0 k = 0 := by
  simp [C2, Matrix.mul_apply, base_Tx_0, base_Tt_0,
    base_T_0, base_Tt_7, base_Tt_23,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)
theorem c0_row (k : Fin 24) : C0 0 k = 0 := by
  simp [C0, Matrix.mul_apply, base_Tt_0, base_X_0,
    base_Y_9, base_L_3, ite_mul] <;> (split_ifs <;> ring)
theorem c1_row (k : Fin 24) : C1 0 k =
    (if k = 14 then (-(16 / 3 : ℝ)) else 0) +
    (if k = 16 then (16 / 3 : ℝ) else 0) := by
  simp [C1, Matrix.mul_apply, base_Y_0, base_X_0,
    base_L_18, base_Tx_9, base_Tt_9, base_Tx_18,
    base_L_13, base_L_17, add_mul, ite_mul, Finset.sum_add_distrib] <;>
      (split_ifs <;> ring)

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) •
    ((mode (a h)).conjTranspose * mode (a h) -
      (1 / 16 : ℂ) • ((mode 0).conjTranspose * mode 0)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
    CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
  ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) •
    (1 : Matrix (Fin 24) (Fin 24) ℂ)

noncomputable def realRow (h : ℝ) (k : Fin 24) : ℝ :=
  (15 * (p h)⁻¹ + 2 * (s h) ^ 4 * (h ^ 2 * (q h) ^ 2)⁻¹ +
    1 / (16 * h ^ 2) + 39 / 64) * (if k = 0 then 1 else 0) +
  (s h * h ^ 3) * (h ^ 2 * (q h) ^ 2)⁻¹ *
    ((if k = 14 then (-(16 / 3 : ℝ)) else 0) +
     (if k = 16 then (16 / 3 : ℝ) else 0))

theorem litN_row (h r : ℝ) (k : Fin 24) :
    ZPN209.litN h r 0 k =
      r ^ 4 * (if k = 0 then (2 : ℝ) else 0) +
      (r * h ^ 3) * ((if k = 14 then (-(16 / 3 : ℝ)) else 0) +
        (if k = 16 then (16 / 3 : ℝ) else 0)) := by
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    c4_row, c2_row, c1_row, c0_row, mul_zero, add_zero]

theorem residual_row (h : ℝ) (k : Fin 24) : residual h 0 k = (realRow h k : ℂ) := by
  simp only [residual, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, gram_row, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, realRow]
  simp only [show ((0 : Fin 24) = k) ↔ k = 0 from eq_comm]
  <;> (split_ifs <;> push_cast <;> ring)

noncomputable def lambda (z : ℝ) : ℝ :=
  64 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2
noncomputable def diagonalPolynomial (z : ℝ) : ℝ :=
  960 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 2 +
  288 * (1 - z ^ 2) ^ 6 * (1 + z ^ 2) ^ 2 +
  (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 2 +
  39 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2
noncomputable def couplingPolynomial (z : ℝ) : ℝ :=
  6144 * z ^ 3 * (1 - z ^ 2) ^ 3 * (1 + z ^ 2) ^ 2

theorem row_clearing (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lambda z * realRow (2 * z / (1 + z ^ 2)) k =
      (if k = 0 then diagonalPolynomial z else 0) +
      (if k = 14 then -couplingPolynomial z else 0) +
      (if k = 16 then couplingPolynomial z else 0) := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  unfold realRow
  rw [chart_p, chart_s z hz0 hz1, chart_q]
  unfold lambda diagonalPolynomial couplingPolynomial
  split_ifs <;> field_simp [hd, hb, hk, hz] <;> ring

noncomputable def realify (A : Matrix (Fin 24) (Fin 24) ℂ) :
    Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
  Fin.addCases
    (fun a => Fin.addCases (fun b => (A a b).re) (fun b => -(A a b).im) c)
    (fun a => Fin.addCases (fun b => (A a b).im) (fun b => (A a b).re) c) r

theorem realify_00_left (h : ℝ) (k : Fin 24) :
    realify (residual h) 0 (Fin.castAdd 24 k) = realRow h k := by
  change realify (residual h) (Fin.castAdd 24 (0 : Fin 24)) (Fin.castAdd 24 k) = _
  simp only [realify, Fin.addCases_left, residual_row, Complex.ofReal_re]
theorem realify_00_right (h : ℝ) (k : Fin 24) :
    realify (residual h) 0 (Fin.natAdd 24 k) = 0 := by
  change realify (residual h) (Fin.castAdd 24 (0 : Fin 24)) (Fin.natAdd 24 k) = _
  simp only [realify, Fin.addCases_left, Fin.addCases_right,
    residual_row, Complex.ofReal_im, neg_zero]
theorem realify_24_left (h : ℝ) (k : Fin 24) :
    realify (residual h) 24 (Fin.castAdd 24 k) = 0 := by
  change realify (residual h) (Fin.natAdd 24 (0 : Fin 24)) (Fin.castAdd 24 k) = _
  simp only [realify, Fin.addCases_left, Fin.addCases_right, residual_row, Complex.ofReal_im]
theorem realify_24_right (h : ℝ) (k : Fin 24) :
    realify (residual h) 24 (Fin.natAdd 24 k) = realRow h k := by
  change realify (residual h) (Fin.natAdd 24 (0 : Fin 24)) (Fin.natAdd 24 k) = _
  simp only [realify, Fin.addCases_right, residual_row, Complex.ofReal_re]

theorem qget_0_0 : B557.pget B016.Q016 0 0 = [297, 0, 7899, 0, 77770, 0, 238485, 0, 334138, 0, 238485, 0, 77770, 0, 7899, 0, 297] := by
  decide +kernel

theorem qget_0_1 : B557.pget B016.Q016 0 1 = [] := by
  decide +kernel

theorem qget_0_2 : B557.pget B016.Q016 0 2 = [] := by
  decide +kernel

theorem qget_0_3 : B557.pget B016.Q016 0 3 = [] := by
  decide +kernel

theorem qget_0_4 : B557.pget B016.Q016 0 4 = [] := by
  decide +kernel

theorem qget_0_5 : B557.pget B016.Q016 0 5 = [] := by
  decide +kernel

theorem qget_0_6 : B557.pget B016.Q016 0 6 = [] := by
  decide +kernel

theorem qget_0_7 : B557.pget B016.Q016 0 7 = [] := by
  decide +kernel

theorem qget_0_8 : B557.pget B016.Q016 0 8 = [] := by
  decide +kernel

theorem qget_0_9 : B557.pget B016.Q016 0 9 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qget_0_10 : B557.pget B016.Q016 0 10 = [] := by
  decide +kernel

theorem qget_0_11 : B557.pget B016.Q016 0 11 = [] := by
  decide +kernel

theorem qget_0_12 : B557.pget B016.Q016 0 12 = [] := by
  decide +kernel

theorem qget_0_13 : B557.pget B016.Q016 0 13 = [] := by
  decide +kernel

theorem qget_0_14 : B557.pget B016.Q016 0 14 = [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] := by
  decide +kernel

theorem qget_0_15 : B557.pget B016.Q016 0 15 = [] := by
  decide +kernel

theorem qget_0_16 : B557.pget B016.Q016 0 16 = [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] := by
  decide +kernel

theorem qget_0_17 : B557.pget B016.Q016 0 17 = [] := by
  decide +kernel

theorem qget_0_18 : B557.pget B016.Q016 0 18 = [] := by
  decide +kernel

theorem qget_0_19 : B557.pget B016.Q016 0 19 = [] := by
  decide +kernel

theorem qget_0_20 : B557.pget B016.Q016 0 20 = [] := by
  decide +kernel

theorem qget_0_21 : B557.pget B016.Q016 0 21 = [] := by
  decide +kernel

theorem qget_0_22 : B557.pget B016.Q016 0 22 = [] := by
  decide +kernel

theorem qget_0_23 : B557.pget B016.Q016 0 23 = [] := by
  decide +kernel

theorem qget_0_24 : B557.pget B016.Q016 0 24 = [] := by
  decide +kernel

theorem qget_0_25 : B557.pget B016.Q016 0 25 = [] := by
  decide +kernel

theorem qget_0_26 : B557.pget B016.Q016 0 26 = [] := by
  decide +kernel

theorem qget_0_27 : B557.pget B016.Q016 0 27 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qget_0_28 : B557.pget B016.Q016 0 28 = [] := by
  decide +kernel

theorem qget_0_29 : B557.pget B016.Q016 0 29 = [] := by
  decide +kernel

theorem qget_0_30 : B557.pget B016.Q016 0 30 = [] := by
  decide +kernel

theorem qget_0_31 : B557.pget B016.Q016 0 31 = [] := by
  decide +kernel

theorem qget_0_32 : B557.pget B016.Q016 0 32 = [] := by
  decide +kernel

theorem qget_0_33 : B557.pget B016.Q016 0 33 = [] := by
  decide +kernel

theorem qget_0_34 : B557.pget B016.Q016 0 34 = [] := by
  decide +kernel

theorem qget_0_35 : B557.pget B016.Q016 0 35 = [] := by
  decide +kernel

theorem qget_0_36 : B557.pget B016.Q016 0 36 = [] := by
  decide +kernel

theorem qget_0_37 : B557.pget B016.Q016 0 37 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qget_0_38 : B557.pget B016.Q016 0 38 = [] := by
  decide +kernel

theorem qget_0_39 : B557.pget B016.Q016 0 39 = [] := by
  decide +kernel

theorem qget_0_40 : B557.pget B016.Q016 0 40 = [] := by
  decide +kernel

theorem qget_0_41 : B557.pget B016.Q016 0 41 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qget_0_42 : B557.pget B016.Q016 0 42 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qget_0_43 : B557.pget B016.Q016 0 43 = [] := by
  decide +kernel

theorem qget_0_44 : B557.pget B016.Q016 0 44 = [] := by
  decide +kernel

theorem qget_0_45 : B557.pget B016.Q016 0 45 = [] := by
  decide +kernel

theorem qget_0_46 : B557.pget B016.Q016 0 46 = [] := by
  decide +kernel

theorem qget_0_47 : B557.pget B016.Q016 0 47 = [] := by
  decide +kernel

theorem qget_24_0 : B557.pget B016.Q016 24 0 = [] := by
  decide +kernel

theorem qget_24_1 : B557.pget B016.Q016 24 1 = [] := by
  decide +kernel

theorem qget_24_2 : B557.pget B016.Q016 24 2 = [] := by
  decide +kernel

theorem qget_24_3 : B557.pget B016.Q016 24 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qget_24_4 : B557.pget B016.Q016 24 4 = [] := by
  decide +kernel

theorem qget_24_5 : B557.pget B016.Q016 24 5 = [] := by
  decide +kernel

theorem qget_24_6 : B557.pget B016.Q016 24 6 = [] := by
  decide +kernel

theorem qget_24_7 : B557.pget B016.Q016 24 7 = [] := by
  decide +kernel

theorem qget_24_8 : B557.pget B016.Q016 24 8 = [] := by
  decide +kernel

theorem qget_24_9 : B557.pget B016.Q016 24 9 = [] := by
  decide +kernel

theorem qget_24_10 : B557.pget B016.Q016 24 10 = [] := by
  decide +kernel

theorem qget_24_11 : B557.pget B016.Q016 24 11 = [] := by
  decide +kernel

theorem qget_24_12 : B557.pget B016.Q016 24 12 = [] := by
  decide +kernel

theorem qget_24_13 : B557.pget B016.Q016 24 13 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qget_24_14 : B557.pget B016.Q016 24 14 = [] := by
  decide +kernel

theorem qget_24_15 : B557.pget B016.Q016 24 15 = [] := by
  decide +kernel

theorem qget_24_16 : B557.pget B016.Q016 24 16 = [] := by
  decide +kernel

theorem qget_24_17 : B557.pget B016.Q016 24 17 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qget_24_18 : B557.pget B016.Q016 24 18 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qget_24_19 : B557.pget B016.Q016 24 19 = [] := by
  decide +kernel

theorem qget_24_20 : B557.pget B016.Q016 24 20 = [] := by
  decide +kernel

theorem qget_24_21 : B557.pget B016.Q016 24 21 = [] := by
  decide +kernel

theorem qget_24_22 : B557.pget B016.Q016 24 22 = [] := by
  decide +kernel

theorem qget_24_23 : B557.pget B016.Q016 24 23 = [] := by
  decide +kernel

theorem qget_24_24 : B557.pget B016.Q016 24 24 = [297, 0, 7899, 0, 77770, 0, 238485, 0, 334138, 0, 238485, 0, 77770, 0, 7899, 0, 297] := by
  decide +kernel

theorem qget_24_25 : B557.pget B016.Q016 24 25 = [] := by
  decide +kernel

theorem qget_24_26 : B557.pget B016.Q016 24 26 = [] := by
  decide +kernel

theorem qget_24_27 : B557.pget B016.Q016 24 27 = [] := by
  decide +kernel

theorem qget_24_28 : B557.pget B016.Q016 24 28 = [] := by
  decide +kernel

theorem qget_24_29 : B557.pget B016.Q016 24 29 = [] := by
  decide +kernel

theorem qget_24_30 : B557.pget B016.Q016 24 30 = [] := by
  decide +kernel

theorem qget_24_31 : B557.pget B016.Q016 24 31 = [] := by
  decide +kernel

theorem qget_24_32 : B557.pget B016.Q016 24 32 = [] := by
  decide +kernel

theorem qget_24_33 : B557.pget B016.Q016 24 33 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qget_24_34 : B557.pget B016.Q016 24 34 = [] := by
  decide +kernel

theorem qget_24_35 : B557.pget B016.Q016 24 35 = [] := by
  decide +kernel

theorem qget_24_36 : B557.pget B016.Q016 24 36 = [] := by
  decide +kernel

theorem qget_24_37 : B557.pget B016.Q016 24 37 = [] := by
  decide +kernel

theorem qget_24_38 : B557.pget B016.Q016 24 38 = [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] := by
  decide +kernel

theorem qget_24_39 : B557.pget B016.Q016 24 39 = [] := by
  decide +kernel

theorem qget_24_40 : B557.pget B016.Q016 24 40 = [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] := by
  decide +kernel

theorem qget_24_41 : B557.pget B016.Q016 24 41 = [] := by
  decide +kernel

theorem qget_24_42 : B557.pget B016.Q016 24 42 = [] := by
  decide +kernel

theorem qget_24_43 : B557.pget B016.Q016 24 43 = [] := by
  decide +kernel

theorem qget_24_44 : B557.pget B016.Q016 24 44 = [] := by
  decide +kernel

theorem qget_24_45 : B557.pget B016.Q016 24 45 = [] := by
  decide +kernel

theorem qget_24_46 : B557.pget B016.Q016 24 46 = [] := by
  decide +kernel

theorem qget_24_47 : B557.pget B016.Q016 24 47 = [] := by
  decide +kernel

theorem qrow_0 (z : ℝ) (j : Fin (24 + 24)) :
    B557.pev (B557.pget B016.Q016 0 j.val) z =
      (if j.val = 0 then diagonalPolynomial z else 0) +
      (if j.val = 14 then -couplingPolynomial z else 0) +
      (if j.val = 16 then couplingPolynomial z else 0) := by
  fin_cases j

  · rw [qget_0_0]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_1]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_2]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_3]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_4]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_5]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_6]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_7]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_8]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_9]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_10]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_11]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_12]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_13]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_14]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_15]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_16]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_17]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_18]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_19]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_20]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_21]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_22]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_23]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_24]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_25]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_26]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_27]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_28]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_29]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_30]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_31]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_32]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_33]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_34]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_35]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_36]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_37]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_38]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_39]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_40]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_41]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_42]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_43]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_44]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_45]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_46]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_0_47]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

theorem qrow_24 (z : ℝ) (j : Fin (24 + 24)) :
    B557.pev (B557.pget B016.Q016 24 j.val) z =
      (if j.val = 24 then diagonalPolynomial z else 0) +
      (if j.val = 38 then -couplingPolynomial z else 0) +
      (if j.val = 40 then couplingPolynomial z else 0) := by
  fin_cases j

  · rw [qget_24_0]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_1]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_2]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_3]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_4]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_5]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_6]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_7]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_8]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_9]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_10]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_11]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_12]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_13]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_14]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_15]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_16]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_17]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_18]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_19]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_20]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_21]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_22]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_23]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_24]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_25]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_26]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_27]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_28]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_29]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_30]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_31]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_32]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_33]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_34]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_35]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_36]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_37]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_38]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_39]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_40]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_41]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_42]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_43]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_44]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_45]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_46]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

  · rw [qget_24_47]
    norm_num [B557.pev, diagonalPolynomial, couplingPolynomial] <;> ring

theorem clearing_row_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (j : Fin (24 + 24)) :
    B557.pev (B557.pget B016.Q016 0 j.val) z =
      lambda z * realify (residual (2 * z / (1 + z ^ 2))) 0 j := by
  rw [qrow_0]
  induction j using Fin.addCases (m := 24) (n := 24) with
  | left k =>
    rw [realify_00_left, row_clearing z hz0 hz1 k, Fin.coe_castAdd]
    have e0 : (k.val = 0) ↔ k = 0 := by
      rw [Fin.ext_iff, show ((0 : Fin 24) : ℕ) = 0 from rfl]
    have e14 : (k.val = 14) ↔ k = 14 := by
      rw [Fin.ext_iff, show ((14 : Fin 24) : ℕ) = 14 from rfl]
    have e16 : (k.val = 16) ↔ k = 16 := by
      rw [Fin.ext_iff, show ((16 : Fin 24) : ℕ) = 16 from rfl]
    simp only [e0, e14, e16]
  | right k =>
    rw [realify_00_right]
    have h0 : 24 + k.val ≠ 0 := by omega
    have h14 : 24 + k.val ≠ 14 := by omega
    have h16 : 24 + k.val ≠ 16 := by omega
    simp [Fin.natAdd, h0, h14, h16]

theorem clearing_row_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (j : Fin (24 + 24)) :
    B557.pev (B557.pget B016.Q016 24 j.val) z =
      lambda z * realify (residual (2 * z / (1 + z ^ 2))) 24 j := by
  rw [qrow_24]
  induction j using Fin.addCases (m := 24) (n := 24) with
  | left k =>
    rw [realify_24_left]
    have h24 : k.val ≠ 24 := by omega
    have h38 : k.val ≠ 38 := by omega
    have h40 : k.val ≠ 40 := by omega
    simp [h24, h38, h40]
  | right k =>
    rw [realify_24_right, row_clearing z hz0 hz1 k, Fin.coe_natAdd]
    have e0 : (24 + k.val = 24) ↔ k = 0 := by
      rw [Fin.ext_iff, show ((0 : Fin 24) : ℕ) = 0 from rfl]; omega
    have e14 : (24 + k.val = 38) ↔ k = 14 := by
      rw [Fin.ext_iff, show ((14 : Fin 24) : ℕ) = 14 from rfl]; omega
    have e16 : (24 + k.val = 40) ↔ k = 16 := by
      rw [Fin.ext_iff, show ((16 : Fin 24) : ℕ) = 16 from rfl]; omega
    simp only [e0, e14, e16]

theorem literal_tail016_row_00
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 0 ∨ i.val = 24) :
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let F4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let J4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift G;
    let R4 : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) •
        (F4.conjTranspose * F4 -
          (1 / 16 : ℂ) • (J4.conjTranspose * J4)) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) •
        (1 : Matrix (Fin 24) (Fin 24) ℂ);
    let Ar : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases
          (fun b => (R4 a b).re) (fun b => -(R4 a b).im) c)
        (fun a => Fin.addCases
          (fun b => (R4 a b).im) (fun b => (R4 a b).re) c) r;
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      (64 * z ^ 2 * (1 - z ^ 2) ^ 2 *
        (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Ar i j := by
  intro h F4 J4 R4 Ar
  have hF : F4 = mode (a h) := rfl
  have hJ : J4 = mode 0 := by simp [J4, mode]
  have hR : R4 = residual h := by simp only [R4, residual, hF, hJ]
  change B557.pev (B557.pget B016.Q016 i.val j.val) z =
    lambda z * realify R4 i j
  rw [hR]
  rcases hi with hi | hi
  · have hi' : i = 0 := Fin.ext (by simpa using hi)
    subst i
    exact clearing_row_0 z hz0 hz1 j
  · have hi' : i = 24 := Fin.ext (by simpa [Fin.coe_ofNat_eq_mod] using hi)
    subst i
    exact clearing_row_24 z hz0 hz1 j

end Row00

/-! Row pair 1/25 (ported from released S16R01 KW627 source). -/
namespace Row01
theorem sum24 {α : Type*} [AddCommMonoid α] (f : Fin 24 → α) : (∑ i, f i) = f 0+ f 1+ f 2+ f 3+ f 4+ f 5+ f 6+ f 7+ f 8+ f 9+ f 10+ f 11+ f 12+ f 13+ f 14+ f 15+ f 16+ f 17+ f 18+ f 19+ f 20+ f 21+ f 22+ f 23 := by
  simp [add_assoc, Fin.sum_univ_succ]

/-- The literal tangential factors of `ZPN209.litN` (definitionally `ZPN209.litTx h r`, `ZPN209.litTt h r`). -/
noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT
open CPhysOutputHermitianSymmetries134 (lift)

/-! ## Sparse literal rows (generated by scripts/gen_rows.py; each proved by kernel case split) -/

theorem x_row1 (j : Fin 24) : X 1 j = (if j = 10 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row1 (B : Mat24) (j : Fin 24) :
    (X * B) 1 j = -B 10 j := by
  simp [Matrix.mul_apply, x_row1, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_row2 (j : Fin 24) : X 2 j = (if j = 11 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row2 (B : Mat24) (j : Fin 24) :
    (X * B) 2 j = -B 11 j := by
  simp [Matrix.mul_apply, x_row2, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_row4 (j : Fin 24) : X 4 j = (if j = 19 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row4 (B : Mat24) (j : Fin 24) :
    (X * B) 4 j = B 19 j := by
  simp [Matrix.mul_apply, x_row4, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_row5 (j : Fin 24) : X 5 j = (if j = 20 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row5 (B : Mat24) (j : Fin 24) :
    (X * B) 5 j = B 20 j := by
  simp [Matrix.mul_apply, x_row5, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_row6 (j : Fin 24) : X 6 j = (if j = 15 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row6 (B : Mat24) (j : Fin 24) :
    (X * B) 6 j = -B 15 j := by
  simp [Matrix.mul_apply, x_row6, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_row10 (j : Fin 24) : X 10 j = (if j = 1 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row10 (B : Mat24) (j : Fin 24) :
    (X * B) 10 j = B 1 j := by
  simp [Matrix.mul_apply, x_row10, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_row11 (j : Fin 24) : X 11 j = (if j = 2 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row11 (B : Mat24) (j : Fin 24) :
    (X * B) 11 j = B 2 j := by
  simp [Matrix.mul_apply, x_row11, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_row12 (j : Fin 24) : X 12 j = (if j = 21 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row12 (B : Mat24) (j : Fin 24) :
    (X * B) 12 j = -B 21 j := by
  simp [Matrix.mul_apply, x_row12, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_row15 (j : Fin 24) : X 15 j = (if j = 6 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row15 (B : Mat24) (j : Fin 24) :
    (X * B) 15 j = B 6 j := by
  simp [Matrix.mul_apply, x_row15, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_row19 (j : Fin 24) : X 19 j = (if j = 4 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row19 (B : Mat24) (j : Fin 24) :
    (X * B) 19 j = -B 4 j := by
  simp [Matrix.mul_apply, x_row19, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_row20 (j : Fin 24) : X 20 j = (if j = 5 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row20 (B : Mat24) (j : Fin 24) :
    (X * B) 20 j = -B 5 j := by
  simp [Matrix.mul_apply, x_row20, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_row21 (j : Fin 24) : X 21 j = (if j = 12 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row21 (B : Mat24) (j : Fin 24) :
    (X * B) 21 j = B 12 j := by
  simp [Matrix.mul_apply, x_row21, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row1 (j : Fin 24) : Y 1 j = (if j = 19 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row1 (B : Mat24) (j : Fin 24) :
    (Y * B) 1 j = -B 19 j := by
  simp [Matrix.mul_apply, y_row1, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row2 (j : Fin 24) : Y 2 j = (if j = 20 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row2 (B : Mat24) (j : Fin 24) :
    (Y * B) 2 j = -B 20 j := by
  simp [Matrix.mul_apply, y_row2, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row4 (j : Fin 24) : Y 4 j = (if j = 10 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row4 (B : Mat24) (j : Fin 24) :
    (Y * B) 4 j = -B 10 j := by
  simp [Matrix.mul_apply, y_row4, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row5 (j : Fin 24) : Y 5 j = (if j = 11 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row5 (B : Mat24) (j : Fin 24) :
    (Y * B) 5 j = -B 11 j := by
  simp [Matrix.mul_apply, y_row5, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row6 (j : Fin 24) : Y 6 j = (if j = 12 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row6 (B : Mat24) (j : Fin 24) :
    (Y * B) 6 j = B 12 j := by
  simp [Matrix.mul_apply, y_row6, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row10 (j : Fin 24) : Y 10 j = (if j = 4 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row10 (B : Mat24) (j : Fin 24) :
    (Y * B) 10 j = B 4 j := by
  simp [Matrix.mul_apply, y_row10, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row11 (j : Fin 24) : Y 11 j = (if j = 5 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row11 (B : Mat24) (j : Fin 24) :
    (Y * B) 11 j = B 5 j := by
  simp [Matrix.mul_apply, y_row11, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row12 (j : Fin 24) : Y 12 j = (if j = 6 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row12 (B : Mat24) (j : Fin 24) :
    (Y * B) 12 j = -B 6 j := by
  simp [Matrix.mul_apply, y_row12, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row15 (j : Fin 24) : Y 15 j = (if j = 21 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row15 (B : Mat24) (j : Fin 24) :
    (Y * B) 15 j = -B 21 j := by
  simp [Matrix.mul_apply, y_row15, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row19 (j : Fin 24) : Y 19 j = (if j = 1 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row19 (B : Mat24) (j : Fin 24) :
    (Y * B) 19 j = B 1 j := by
  simp [Matrix.mul_apply, y_row19, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row20 (j : Fin 24) : Y 20 j = (if j = 2 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row20 (B : Mat24) (j : Fin 24) :
    (Y * B) 20 j = B 2 j := by
  simp [Matrix.mul_apply, y_row20, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row21 (j : Fin 24) : Y 21 j = (if j = 15 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row21 (B : Mat24) (j : Fin 24) :
    (Y * B) 21 j = B 15 j := by
  simp [Matrix.mul_apply, y_row21, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row1 (j : Fin 24) : L 1 j = (if j = 2 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row1 (B : Mat24) (j : Fin 24) :
    (L * B) 1 j = -B 2 j := by
  simp [Matrix.mul_apply, l_row1, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row2 (j : Fin 24) : L 2 j = (if j = 1 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row2 (B : Mat24) (j : Fin 24) :
    (L * B) 2 j = B 1 j := by
  simp [Matrix.mul_apply, l_row2, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row4 (j : Fin 24) : L 4 j = (if j = 5 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row4 (B : Mat24) (j : Fin 24) :
    (L * B) 4 j = -B 5 j := by
  simp [Matrix.mul_apply, l_row4, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row5 (j : Fin 24) : L 5 j = (if j = 4 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row5 (B : Mat24) (j : Fin 24) :
    (L * B) 5 j = B 4 j := by
  simp [Matrix.mul_apply, l_row5, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row6 (j : Fin 24) : L 6 j = 0 := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row6 (B : Mat24) (j : Fin 24) :
    (L * B) 6 j = 0 := by
  simp [Matrix.mul_apply, l_row6, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row10 (j : Fin 24) : L 10 j = (if j = 11 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row10 (B : Mat24) (j : Fin 24) :
    (L * B) 10 j = -B 11 j := by
  simp [Matrix.mul_apply, l_row10, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row11 (j : Fin 24) : L 11 j = (if j = 10 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row11 (B : Mat24) (j : Fin 24) :
    (L * B) 11 j = B 10 j := by
  simp [Matrix.mul_apply, l_row11, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row12 (j : Fin 24) : L 12 j = 0 := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row12 (B : Mat24) (j : Fin 24) :
    (L * B) 12 j = 0 := by
  simp [Matrix.mul_apply, l_row12, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row15 (j : Fin 24) : L 15 j = 0 := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row15 (B : Mat24) (j : Fin 24) :
    (L * B) 15 j = 0 := by
  simp [Matrix.mul_apply, l_row15, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row19 (j : Fin 24) : L 19 j = (if j = 20 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row19 (B : Mat24) (j : Fin 24) :
    (L * B) 19 j = -B 20 j := by
  simp [Matrix.mul_apply, l_row19, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row20 (j : Fin 24) : L 20 j = (if j = 19 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row20 (B : Mat24) (j : Fin 24) :
    (L * B) 20 j = B 19 j := by
  simp [Matrix.mul_apply, l_row20, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row21 (j : Fin 24) : L 21 j = 0 := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row21 (B : Mat24) (j : Fin 24) :
    (L * B) 21 j = 0 := by
  simp [Matrix.mul_apply, l_row21, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row1 (j : Fin 24) : Tx 1 j = (if j = 6 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tx, Matrix.add_apply, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row1 (B : Mat24) (j : Fin 24) :
    (Tx * B) 1 j = -B 6 j := by
  simp [Matrix.mul_apply, tx_row1, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row2 (j : Fin 24) : Tx 2 j = (if j = 21 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tx, Matrix.add_apply, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row2 (B : Mat24) (j : Fin 24) :
    (Tx * B) 2 j = -B 21 j := by
  simp [Matrix.mul_apply, tx_row2, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row4 (j : Fin 24) : Tx 4 j = (if j = 21 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tx, Matrix.add_apply, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row4 (B : Mat24) (j : Fin 24) :
    (Tx * B) 4 j = B 21 j := by
  simp [Matrix.mul_apply, tx_row4, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row5 (j : Fin 24) : Tx 5 j = (if j = 6 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tx, Matrix.add_apply, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row5 (B : Mat24) (j : Fin 24) :
    (Tx * B) 5 j = -B 6 j := by
  simp [Matrix.mul_apply, tx_row5, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row6 (j : Fin 24) : Tx 6 j = (if j = 1 then (-1 : ℝ) else 0) + (if j = 5 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tx, Matrix.add_apply, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row6 (B : Mat24) (j : Fin 24) :
    (Tx * B) 6 j = -B 1 j + -B 5 j := by
  simp [Matrix.mul_apply, tx_row6, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row10 (j : Fin 24) : Tx 10 j = (if j = 15 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tx, Matrix.add_apply, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row10 (B : Mat24) (j : Fin 24) :
    (Tx * B) 10 j = B 15 j := by
  simp [Matrix.mul_apply, tx_row10, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row11 (j : Fin 24) : Tx 11 j = (if j = 12 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tx, Matrix.add_apply, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row11 (B : Mat24) (j : Fin 24) :
    (Tx * B) 11 j = -B 12 j := by
  simp [Matrix.mul_apply, tx_row11, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row12 (j : Fin 24) : Tx 12 j = (if j = 11 then (-1 : ℝ) else 0) + (if j = 19 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tx, Matrix.add_apply, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row12 (B : Mat24) (j : Fin 24) :
    (Tx * B) 12 j = -B 11 j + -B 19 j := by
  simp [Matrix.mul_apply, tx_row12, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row15 (j : Fin 24) : Tx 15 j = (if j = 10 then (1 : ℝ) else 0) + (if j = 20 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tx, Matrix.add_apply, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row15 (B : Mat24) (j : Fin 24) :
    (Tx * B) 15 j = B 10 j + -B 20 j := by
  simp [Matrix.mul_apply, tx_row15, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row19 (j : Fin 24) : Tx 19 j = (if j = 12 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tx, Matrix.add_apply, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row19 (B : Mat24) (j : Fin 24) :
    (Tx * B) 19 j = -B 12 j := by
  simp [Matrix.mul_apply, tx_row19, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row20 (j : Fin 24) : Tx 20 j = (if j = 15 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tx, Matrix.add_apply, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row20 (B : Mat24) (j : Fin 24) :
    (Tx * B) 20 j = -B 15 j := by
  simp [Matrix.mul_apply, tx_row20, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row21 (j : Fin 24) : Tx 21 j = (if j = 2 then (-1 : ℝ) else 0) + (if j = 4 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tx, Matrix.add_apply, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row21 (B : Mat24) (j : Fin 24) :
    (Tx * B) 21 j = -B 2 j + B 4 j := by
  simp [Matrix.mul_apply, tx_row21, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row1 (j : Fin 24) : Tt 1 j = (if j = 5 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row1 (B : Mat24) (j : Fin 24) :
    (Tt * B) 1 j = -B 5 j := by
  simp [Matrix.mul_apply, tt_row1, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row2 (j : Fin 24) : Tt 2 j = (if j = 4 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row2 (B : Mat24) (j : Fin 24) :
    (Tt * B) 2 j = B 4 j := by
  simp [Matrix.mul_apply, tt_row2, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row4 (j : Fin 24) : Tt 4 j = (if j = 2 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row4 (B : Mat24) (j : Fin 24) :
    (Tt * B) 4 j = B 2 j := by
  simp [Matrix.mul_apply, tt_row4, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row5 (j : Fin 24) : Tt 5 j = (if j = 1 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row5 (B : Mat24) (j : Fin 24) :
    (Tt * B) 5 j = -B 1 j := by
  simp [Matrix.mul_apply, tt_row5, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row6 (j : Fin 24) : Tt 6 j = 0 := by
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row6 (B : Mat24) (j : Fin 24) :
    (Tt * B) 6 j = 0 := by
  simp [Matrix.mul_apply, tt_row6, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row10 (j : Fin 24) : Tt 10 j = (if j = 20 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row10 (B : Mat24) (j : Fin 24) :
    (Tt * B) 10 j = -B 20 j := by
  simp [Matrix.mul_apply, tt_row10, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row11 (j : Fin 24) : Tt 11 j = (if j = 19 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row11 (B : Mat24) (j : Fin 24) :
    (Tt * B) 11 j = B 19 j := by
  simp [Matrix.mul_apply, tt_row11, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row12 (j : Fin 24) : Tt 12 j = 0 := by
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row12 (B : Mat24) (j : Fin 24) :
    (Tt * B) 12 j = 0 := by
  simp [Matrix.mul_apply, tt_row12, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row15 (j : Fin 24) : Tt 15 j = 0 := by
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row15 (B : Mat24) (j : Fin 24) :
    (Tt * B) 15 j = 0 := by
  simp [Matrix.mul_apply, tt_row15, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row19 (j : Fin 24) : Tt 19 j = (if j = 11 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row19 (B : Mat24) (j : Fin 24) :
    (Tt * B) 19 j = B 11 j := by
  simp [Matrix.mul_apply, tt_row19, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row20 (j : Fin 24) : Tt 20 j = (if j = 10 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row20 (B : Mat24) (j : Fin 24) :
    (Tt * B) 20 j = -B 10 j := by
  simp [Matrix.mul_apply, tt_row20, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row21 (j : Fin 24) : Tt 21 j = 0 := by
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row21 (B : Mat24) (j : Fin 24) :
    (Tt * B) 21 j = 0 := by
  simp [Matrix.mul_apply, tt_row21, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

/-! ## Row 1 of the literal numerator litN -/

theorem n_row1 (h r : ℝ) (j : Fin 24) :
    ZPN209.litN h r 1 j =
      (if j = 1 then 2 * r ^ 4 + 8 * r ^ 2 * h ^ 2 + 16 * h ^ 4 else 0) +
      (if j = 5 then -(32 / 3) * h ^ 4 else 0) +
      (if j = 15 then -(16 / 3) * r * h ^ 3 else 0) +
      (if j = 20 then -(32 / 3) * r * h ^ 3 else 0) := by
  change ((-8*h^2*(r^2+4*h^2/3)) • Tt +
    ((r^2+4*h^2/3)+8*h^2/3) • (r^2 • Tx + (r^2+4*h^2) • Tt) -
    (16*r*h^3/3) • (Y*L) - (16*h^4/3) • (X*Y*L) +
    X * ((2*r*h*(r^2+4*h^2/3)) • (Tx+Tt) -
      (2*r*h) • (r^2 • Tx + (r^2+4*h^2) • Tt)) +
    Y * ((2*r*h*(r^2+4*h^2/3)) • (L*Tx-Tx*L) -
      (2*r*h) • (L*(r^2 • Tx+(r^2+4*h^2) • Tt) -
        (r^2 • Tx+(r^2+4*h^2) • Tt)*L)) +
    (r^2 • Tx+(r^2+4*h^2) • Tt)*(r^2 • Tx+(r^2+4*h^2) • Tt)) 1 j = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    x_mul_row1, x_row1, x_mul_row2, x_row2, x_mul_row4, x_row4, x_mul_row5, x_row5, x_mul_row6, x_row6, x_mul_row10, x_row10, x_mul_row11, x_row11, x_mul_row12, x_row12, x_mul_row15, x_row15, x_mul_row19, x_row19, x_mul_row20, x_row20, x_mul_row21, x_row21, y_mul_row1, y_row1, y_mul_row2, y_row2, y_mul_row4, y_row4, y_mul_row5, y_row5, y_mul_row6, y_row6, y_mul_row10, y_row10, y_mul_row11, y_row11, y_mul_row12, y_row12, y_mul_row15, y_row15, y_mul_row19, y_row19, y_mul_row20, y_row20, y_mul_row21, y_row21, l_mul_row1, l_row1, l_mul_row2, l_row2, l_mul_row4, l_row4, l_mul_row5, l_row5, l_mul_row6, l_row6, l_mul_row10, l_row10, l_mul_row11, l_row11, l_mul_row12, l_row12, l_mul_row15, l_row15, l_mul_row19, l_row19, l_mul_row20, l_row20, l_mul_row21, l_row21, tx_mul_row1, tx_row1, tx_mul_row2, tx_row2, tx_mul_row4, tx_row4, tx_mul_row5, tx_row5, tx_mul_row6, tx_row6, tx_mul_row10, tx_row10, tx_mul_row11, tx_row11, tx_mul_row12, tx_row12, tx_mul_row15, tx_row15, tx_mul_row19, tx_row19, tx_mul_row20, tx_row20, tx_mul_row21, tx_row21, tt_mul_row1, tt_row1, tt_mul_row2, tt_row2, tt_mul_row4, tt_row4, tt_mul_row5, tt_row5, tt_mul_row6, tt_row6, tt_mul_row10, tt_row10, tt_mul_row11, tt_row11, tt_mul_row12, tt_row12, tt_mul_row15, tt_row15, tt_mul_row19, tt_row19, tt_mul_row20, tt_row20, tt_mul_row21, tt_row21]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

/-! ## The Gram rows of the literal modes -/

noncomputable def mode (b : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  ((4 : ℂ) * Complex.I) • 1 + lift (G + b • L)

theorem j_row0 (k : Fin 8) : KWCPhys363.j 0 k = 0 := by
  fin_cases k
  · exact KWCPhysFrame007.j_entry0_0
  · exact KWCPhysFrame007.j_entry0_1
  · exact KWCPhysFrame007.j_entry0_2
  · exact KWCPhysFrame007.j_entry0_3
  · exact KWCPhysFrame007.j_entry0_4
  · exact KWCPhysFrame007.j_entry0_5
  · exact KWCPhysFrame007.j_entry0_6
  · exact KWCPhysFrame007.j_entry0_7

theorem j_col0 (k : Fin 8) : KWCPhys363.j k 0 = 0 := by
  fin_cases k
  · exact KWCPhysFrame007.j_entry0_0
  · exact KWCPhysFrame007.j_entry1_0
  · exact KWCPhysFrame007.j_entry2_0
  · exact KWCPhysFrame007.j_entry3_0
  · exact KWCPhysFrame007.j_entry4_0
  · exact KWCPhysFrame007.j_entry5_0
  · exact KWCPhysFrame007.j_entry6_0
  · exact KWCPhysFrame007.j_entry7_0

theorem g_row1 (j : Fin 24) : G 1 j = if j = 2 then -1 else 0 := by
  have h0 : slot 1 = 0 := by decide
  have hg : G 1 j = L 1 j := by
    simp only [G, Matrix.add_apply, kr, h0, j_row0, zero_mul, zero_add]
  rw [hg, l_row1]

theorem g_row2 (j : Fin 24) : G 2 j = if j = 1 then 1 else 0 := by
  have h0 : slot 2 = 0 := by decide
  have hg : G 2 j = L 2 j := by
    simp only [G, Matrix.add_apply, kr, h0, j_row0, zero_mul, zero_add]
  rw [hg, l_row2]

theorem g_col1 (k : Fin 24) : G k 1 = if k = 2 then 1 else 0 := by
  have h0 : slot 1 = 0 := by decide
  have hg : G k 1 = L k 1 := by
    simp only [G, Matrix.add_apply, kr, h0, j_col0, zero_mul, zero_add]
  rw [hg]
  fin_cases k <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_col1 (k : Fin 24) : L k 1 = if k = 2 then 1 else 0 := by
  fin_cases k <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mode_col1 (b : ℝ) (k : Fin 24) :
    mode b k 1 = (if k = 1 then 4 * Complex.I else 0) +
      (if k = 2 then ((1 + b : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Matrix.one_apply, g_col1, l_col1]
  by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> subst_vars <;> simp_all <;> push_cast <;> ring

theorem mode_row1 (b : ℝ) (j : Fin 24) :
    mode b 1 j = (if j = 1 then 4 * Complex.I else 0) +
      (if j = 2 then ((-(1 + b) : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Matrix.one_apply, g_row1, l_row1]
  by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;> subst_vars <;> simp_all [eq_comm] <;> push_cast <;> ring

theorem mode_row2 (b : ℝ) (j : Fin 24) :
    mode b 2 j = (if j = 2 then 4 * Complex.I else 0) +
      (if j = 1 then ((1 + b : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Matrix.one_apply, g_row2, l_row2]
  by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;> subst_vars <;> simp_all [eq_comm] <;> push_cast <;> ring

theorem gram_row1 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 1 j =
      (if j = 1 then ((16 + (1 + b) ^ 2 : ℝ) : ℂ) else 0) +
      (if j = 2 then ((8 * (1 + b) : ℝ) : ℂ) * Complex.I else 0) := by
  have hs : ((mode b).conjTranspose * mode b) 1 j =
      star (4 * Complex.I) * mode b 1 j + star (((1 + b : ℝ) : ℂ)) * mode b 2 j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_col1, sum24]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  rw [hs, mode_row1, mode_row2]
  by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;> subst_vars <;>
    simp_all <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring

/-! ## The residual row -/

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) •
    ((mode (a h)).conjTranspose * mode (a h) -
      (1 / 16 : ℂ) • ((mode 0).conjTranspose * mode 0)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) • 1

noncomputable def c11 (h : ℝ) : ℝ :=
  (p h)⁻¹ * (16 + (1 + a h) ^ 2 - 17 / 16) +
    (h ^ 2 * (q h) ^ 2)⁻¹ * (2 * (s h) ^ 4 + 8 * (s h) ^ 2 * h ^ 2 + 16 * h ^ 4) +
    (1 / (16 * h ^ 2) + 39 / 64)
noncomputable def c12 (h : ℝ) : ℝ := (p h)⁻¹ * (8 * (1 + a h) - 1 / 2)
noncomputable def c5 (h : ℝ) : ℝ := (h ^ 2 * (q h) ^ 2)⁻¹ * (-(32 / 3) * h ^ 4)
noncomputable def c15 (h : ℝ) : ℝ := (h ^ 2 * (q h) ^ 2)⁻¹ * (-(16 / 3) * s h * h ^ 3)
noncomputable def c20 (h : ℝ) : ℝ := (h ^ 2 * (q h) ^ 2)⁻¹ * (-(32 / 3) * s h * h ^ 3)

theorem real_pow_re (x : ℝ) (n : ℕ) : ((x : ℂ)^n).re = x^n := by
  rw [← Complex.ofReal_pow]
  rfl

theorem real_pow_im (x : ℝ) (n : ℕ) : ((x : ℂ)^n).im = 0 := by
  rw [← Complex.ofReal_pow]
  rfl

theorem residual_row1 (h : ℝ) (j : Fin 24) :
    residual h 1 j = if j = 1 then (c11 h : ℂ) else if j = 2 then (c12 h : ℂ) * Complex.I else
      if j = 5 then (c5 h : ℂ) else if j = 15 then (c15 h : ℂ) else
      if j = 20 then (c20 h : ℂ) else 0 := by
  have n1_2 : (1 : Fin 24) ≠ 2 := by decide
  have n1_5 : (1 : Fin 24) ≠ 5 := by decide
  have n1_15 : (1 : Fin 24) ≠ 15 := by decide
  have n1_20 : (1 : Fin 24) ≠ 20 := by decide
  have n2_1 : (2 : Fin 24) ≠ 1 := by decide
  have n2_5 : (2 : Fin 24) ≠ 5 := by decide
  have n2_15 : (2 : Fin 24) ≠ 15 := by decide
  have n2_20 : (2 : Fin 24) ≠ 20 := by decide
  have n5_1 : (5 : Fin 24) ≠ 1 := by decide
  have n5_2 : (5 : Fin 24) ≠ 2 := by decide
  have n5_15 : (5 : Fin 24) ≠ 15 := by decide
  have n5_20 : (5 : Fin 24) ≠ 20 := by decide
  have n15_1 : (15 : Fin 24) ≠ 1 := by decide
  have n15_2 : (15 : Fin 24) ≠ 2 := by decide
  have n15_5 : (15 : Fin 24) ≠ 5 := by decide
  have n15_20 : (15 : Fin 24) ≠ 20 := by decide
  have n20_1 : (20 : Fin 24) ≠ 1 := by decide
  have n20_2 : (20 : Fin 24) ≠ 2 := by decide
  have n20_5 : (20 : Fin 24) ≠ 5 := by decide
  have n20_15 : (20 : Fin 24) ≠ 15 := by decide
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row1, lift, Matrix.map_apply, n_row1, Matrix.one_apply]
  by_cases e1 : j = 1
  · subst e1
    simp only [n1_2, n1_5, n1_15, n1_20, n2_1, n2_5, n2_15, n2_20, n5_1, n5_2, n5_15, n5_20, n15_1, n15_2, n15_5, n15_20, n20_1, n20_2, n20_5, n20_15, if_true, if_false, ite_true, ite_false, eq_self_iff_true]
    apply Complex.ext <;>
    simp only [c11, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    norm_num [real_pow_re, real_pow_im] <;> ring
  by_cases e2 : j = 2
  · subst e2
    simp only [n1_2, n1_5, n1_15, n1_20, n2_1, n2_5, n2_15, n2_20, n5_1, n5_2, n5_15, n5_20, n15_1, n15_2, n15_5, n15_20, n20_1, n20_2, n20_5, n20_15, if_true, if_false, ite_true, ite_false, eq_self_iff_true]
    apply Complex.ext <;>
    simp only [c12, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    norm_num [real_pow_re, real_pow_im] <;> ring
  by_cases e5 : j = 5
  · subst e5
    simp only [n1_2, n1_5, n1_15, n1_20, n2_1, n2_5, n2_15, n2_20, n5_1, n5_2, n5_15, n5_20, n15_1, n15_2, n15_5, n15_20, n20_1, n20_2, n20_5, n20_15, if_true, if_false, ite_true, ite_false, eq_self_iff_true]
    apply Complex.ext <;>
    simp only [c5, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    norm_num [real_pow_re, real_pow_im] <;> ring
  by_cases e15 : j = 15
  · subst e15
    simp only [n1_2, n1_5, n1_15, n1_20, n2_1, n2_5, n2_15, n2_20, n5_1, n5_2, n5_15, n5_20, n15_1, n15_2, n15_5, n15_20, n20_1, n20_2, n20_5, n20_15, if_true, if_false, ite_true, ite_false, eq_self_iff_true]
    apply Complex.ext <;>
    simp only [c15, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    norm_num [real_pow_re, real_pow_im] <;> ring
  by_cases e20 : j = 20
  · subst e20
    simp only [n1_2, n1_5, n1_15, n1_20, n2_1, n2_5, n2_15, n2_20, n5_1, n5_2, n5_15, n5_20, n15_1, n15_2, n15_5, n15_20, n20_1, n20_2, n20_5, n20_15, if_true, if_false, ite_true, ite_false, eq_self_iff_true]
    apply Complex.ext <;>
    simp only [c20, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    norm_num [real_pow_re, real_pow_im] <;> ring
  simp [e1, e2, e5, e15, e20, Ne.symm e1]

theorem residual_row1_re (h : ℝ) (j : Fin 24) :
    (residual h 1 j).re = if j = 1 then c11 h else if j = 5 then c5 h else
      if j = 15 then c15 h else if j = 20 then c20 h else 0 := by
  rw [residual_row1]
  split_ifs <;> simp_all

theorem residual_row1_im (h : ℝ) (j : Fin 24) :
    (residual h 1 j).im = if j = 2 then c12 h else 0 := by
  rw [residual_row1]
  split_ifs <;> simp_all

theorem castLT1 (hh : (1 : Fin (24+24)).val < 24) :
    (Fin.castLT (1 : Fin (24+24)) hh : Fin 24) = 1 := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]

theorem subNat25 (hh : 24 ≤ (25 : Fin (24+24)).val) :
    Fin.subNat 24 (25 : Fin (24+24)) hh = (1 : Fin 24) := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]

noncomputable def realification (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases
    (fun a => Fin.addCases (fun b => (residual h a b).re)
      (fun b => -(residual h a b).im) c)
    (fun a => Fin.addCases (fun b => (residual h a b).im)
      (fun b => (residual h a b).re) c) r

theorem realification_row1 (h : ℝ) (j : Fin (24+24)) :
    realification h 1 j = if j = 1 then c11 h else if j = 5 then c5 h else
      if j = 15 then c15 h else if j = 20 then c20 h else
      if j = 26 then -c12 h else 0 := by
  fin_cases j <;> norm_num [realification, residual_row1_re, residual_row1_im,
    Fin.addCases, castLT1, subNat25, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row25 (h : ℝ) (j : Fin (24+24)) :
    realification h 25 j = if j = 2 then c12 h else if j = 25 then c11 h else
      if j = 29 then c5 h else if j = 39 then c15 h else
      if j = 44 then c20 h else 0 := by
  fin_cases j <;> norm_num [realification, residual_row1_re, residual_row1_im,
    Fin.addCases, castLT1, subNat25, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

/-! ## Frozen Q016 rows 1 and 25 (kernel decision on the literal data) -/

theorem q_list1 : ∀ j : Fin (24+24),
    B557.pget B016.Q016 1 j.val = if j = 1 then [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] else if j = 5 then [0, 0, 0, 0, -24576, 0, 0, 0, 49152, 0, 0, 0, -24576, 0, 0, 0, 0] else if j = 15 then [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] else if j = 20 then [0, 0, 0, -12288, 0, 12288, 0, 24576, 0, -24576, 0, -12288, 0, 12288, 0, 0, 0] else if j = 26 then [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] else if j = 10 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 28 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 35 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 36 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 43 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else [] := by
  decide +kernel

theorem q_list25 : ∀ j : Fin (24+24),
    B557.pget B016.Q016 25 j.val = if j = 2 then [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] else if j = 25 then [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] else if j = 29 then [0, 0, 0, 0, -24576, 0, 0, 0, 49152, 0, 0, 0, -24576, 0, 0, 0, 0] else if j = 39 then [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] else if j = 44 then [0, 0, 0, -12288, 0, 12288, 0, 24576, 0, -24576, 0, -12288, 0, 12288, 0, 0, 0] else if j = 4 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 11 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 12 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 19 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 34 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else [] := by
  decide +kernel

noncomputable def scale (z : ℝ) : ℝ := 64*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2

noncomputable def PD (z : ℝ) : ℝ := 297 + 13047*z^2 + 97810*z^4 + 248697*z^6 +
  324778*z^8 + 248697*z^10 + 97810*z^12 + 13047*z^14 + 297*z^16
noncomputable def P5 (z : ℝ) : ℝ := -24576*z^4 + 49152*z^8 - 24576*z^12
noncomputable def P15 (z : ℝ) : ℝ := -6144*z^3 + 6144*z^5 + 12288*z^7 - 12288*z^9 -
  6144*z^11 + 6144*z^13
noncomputable def P20 (z : ℝ) : ℝ := -12288*z^3 + 12288*z^5 + 24576*z^7 - 24576*z^9 -
  12288*z^11 + 12288*z^13
noncomputable def P26 (z : ℝ) : ℝ := 4896*z^2 - 6720*z^4 - 127776*z^6 - 232320*z^8 -
  127776*z^10 - 6720*z^12 + 4896*z^14

theorem pev_LD (z : ℝ) : B557.pev [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] z = PD z := by
  simp only [B557.pev, PD, P5, P15, P20, P26]
  push_cast
  ring

theorem pev_L5 (z : ℝ) : B557.pev [0, 0, 0, 0, -24576, 0, 0, 0, 49152, 0, 0, 0, -24576, 0, 0, 0, 0] z = P5 z := by
  simp only [B557.pev, PD, P5, P15, P20, P26]
  push_cast
  ring

theorem pev_L15 (z : ℝ) : B557.pev [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] z = P15 z := by
  simp only [B557.pev, PD, P5, P15, P20, P26]
  push_cast
  ring

theorem pev_L20 (z : ℝ) : B557.pev [0, 0, 0, -12288, 0, 12288, 0, 24576, 0, -24576, 0, -12288, 0, 12288, 0, 0, 0] z = P20 z := by
  simp only [B557.pev, PD, P5, P15, P20, P26]
  push_cast
  ring

theorem pev_L26 (z : ℝ) : B557.pev [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] z = P26 z := by
  simp only [B557.pev, PD, P5, P15, P20, P26]
  push_cast
  ring

theorem pev_L2 (z : ℝ) : B557.pev [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] z = -P26 z := by
  simp only [B557.pev, PD, P5, P15, P20, P26]
  push_cast
  ring

theorem pev_Z (z : ℝ) : B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0 := by
  simp only [B557.pev, PD, P5, P15, P20, P26]
  push_cast
  ring

theorem pev_nil (z : ℝ) : B557.pev [] z = 0 := by
  simp only [B557.pev]

theorem q_row1 (z : ℝ) (j : Fin (24+24)) :
    B557.pev (B557.pget B016.Q016 1 j.val) z =
      if j = 1 then PD z else if j = 5 then P5 z else if j = 15 then P15 z else
      if j = 20 then P20 z else if j = 26 then P26 z else 0 := by
  refine (congrArg (fun l => B557.pev l z) (q_list1 j)).trans ?_
  by_cases e1 : j = 1
  · simp only [if_pos e1]
    exact pev_LD z
  simp only [if_neg e1]
  by_cases e5 : j = 5
  · simp only [if_pos e5]
    exact pev_L5 z
  simp only [if_neg e5]
  by_cases e15 : j = 15
  · simp only [if_pos e15]
    exact pev_L15 z
  simp only [if_neg e15]
  by_cases e20 : j = 20
  · simp only [if_pos e20]
    exact pev_L20 z
  simp only [if_neg e20]
  by_cases e26 : j = 26
  · simp only [if_pos e26]
    exact pev_L26 z
  simp only [if_neg e26]
  by_cases e10 : j = 10
  · simp only [if_pos e10]
    exact pev_Z z
  simp only [if_neg e10]
  by_cases e28 : j = 28
  · simp only [if_pos e28]
    exact pev_Z z
  simp only [if_neg e28]
  by_cases e35 : j = 35
  · simp only [if_pos e35]
    exact pev_Z z
  simp only [if_neg e35]
  by_cases e36 : j = 36
  · simp only [if_pos e36]
    exact pev_Z z
  simp only [if_neg e36]
  by_cases e43 : j = 43
  · simp only [if_pos e43]
    exact pev_Z z
  simp only [if_neg e43]
  exact pev_nil z

theorem q_row25 (z : ℝ) (j : Fin (24+24)) :
    B557.pev (B557.pget B016.Q016 25 j.val) z =
      if j = 2 then -P26 z else if j = 25 then PD z else if j = 29 then P5 z else
      if j = 39 then P15 z else if j = 44 then P20 z else 0 := by
  refine (congrArg (fun l => B557.pev l z) (q_list25 j)).trans ?_
  by_cases e2 : j = 2
  · simp only [if_pos e2]
    exact pev_L2 z
  simp only [if_neg e2]
  by_cases e25 : j = 25
  · simp only [if_pos e25]
    exact pev_LD z
  simp only [if_neg e25]
  by_cases e29 : j = 29
  · simp only [if_pos e29]
    exact pev_L5 z
  simp only [if_neg e29]
  by_cases e39 : j = 39
  · simp only [if_pos e39]
    exact pev_L15 z
  simp only [if_neg e39]
  by_cases e44 : j = 44
  · simp only [if_pos e44]
    exact pev_L20 z
  simp only [if_neg e44]
  by_cases e4 : j = 4
  · simp only [if_pos e4]
    exact pev_Z z
  simp only [if_neg e4]
  by_cases e11 : j = 11
  · simp only [if_pos e11]
    exact pev_Z z
  simp only [if_neg e11]
  by_cases e12 : j = 12
  · simp only [if_pos e12]
    exact pev_Z z
  simp only [if_neg e12]
  by_cases e19 : j = 19
  · simp only [if_pos e19]
    exact pev_Z z
  simp only [if_neg e19]
  by_cases e34 : j = 34
  · simp only [if_pos e34]
    exact pev_Z z
  simp only [if_neg e34]
  exact pev_nil z

theorem chart_p (z : ℝ) : p (2*z/(1+z^2)) = (1-z^2)^2/(1+z^2)^2 := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  unfold p
  field_simp
  ring

theorem chart_s (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    s (2*z/(1+z^2)) = (1-z^2)/(1+z^2) := by
  have hb : 0 ≤ (1-z^2)/(1+z^2) := div_nonneg (by nlinarith) (by positivity)
  unfold s
  rw [chart_p, ← div_pow]
  exact Real.sqrt_sq hb

theorem chart_q (z : ℝ) : q (2*z/(1+z^2)) = (3*z^4+10*z^2+3)/(3*(1+z^2)^2) := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  unfold q
  field_simp
  ring

theorem chart_a (z : ℝ) : a (2*z/(1+z^2)) = -6*(1-z^2)^2/(3*z^4+10*z^2+3) := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  unfold a
  rw [chart_p, chart_q]
  field_simp
  ring

/-! ## Clearing the strict-chart denominators on 0<z<1 -/

theorem clear_c11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * c11 (2*z/(1+z^2)) = PD z := by
  have hp := chart_p z
  have hs := chart_s z hz0 hz1
  have hq := chart_q z
  have ha := chart_a z
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold c11
  rw [hp, hs, hq, ha]
  unfold scale PD
  field_simp [hd, hb, hk, hz]
  ring

theorem clear_c12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * c12 (2*z/(1+z^2)) = -P26 z := by
  have hp := chart_p z
  have hs := chart_s z hz0 hz1
  have hq := chart_q z
  have ha := chart_a z
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold c12
  rw [hp, ha]
  unfold scale P26
  field_simp [hd, hb, hk, hz]
  ring

theorem clear_c5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * c5 (2*z/(1+z^2)) = P5 z := by
  have hp := chart_p z
  have hs := chart_s z hz0 hz1
  have hq := chart_q z
  have ha := chart_a z
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold c5
  rw [hq]
  unfold scale P5
  field_simp [hd, hb, hk, hz]
  ring

theorem clear_c15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * c15 (2*z/(1+z^2)) = P15 z := by
  have hp := chart_p z
  have hs := chart_s z hz0 hz1
  have hq := chart_q z
  have ha := chart_a z
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold c15
  rw [hs, hq]
  unfold scale P15
  field_simp [hd, hb, hk, hz]
  ring

theorem clear_c20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * c20 (2*z/(1+z^2)) = P20 z := by
  have hp := chart_p z
  have hs := chart_s z hz0 hz1
  have hq := chart_q z
  have ha := chart_a z
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold c20
  rw [hs, hq]
  unfold scale P20
  field_simp [hd, hb, hk, hz]
  ring

/-! ## Assembly -/

theorem literal_rows_reduced
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 1 ∨ i.val = 25) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have k11 := clear_c11 z hz0 hz1
  have k12 := clear_c12 z hz0 hz1
  have k5 := clear_c5 z hz0 hz1
  have k15 := clear_c15 z hz0 hz1
  have k20 := clear_c20 z hz0 hz1
  rcases hi with hi | hi
  · have he : i = (1 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 1 j.val) z = _
    simp only [q_row1, realification_row1]
    by_cases e1 : j = 1
    · simp only [if_pos e1]
      linarith
    simp only [if_neg e1]
    by_cases e5 : j = 5
    · simp only [if_pos e5]
      linarith
    simp only [if_neg e5]
    by_cases e15 : j = 15
    · simp only [if_pos e15]
      linarith
    simp only [if_neg e15]
    by_cases e20 : j = 20
    · simp only [if_pos e20]
      linarith
    simp only [if_neg e20]
    by_cases e26 : j = 26
    · simp only [if_pos e26]
      linarith
    simp only [if_neg e26]
    ring
  · have he : i = (25 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 25 j.val) z = _
    simp only [q_row25, realification_row25]
    by_cases e2 : j = 2
    · simp only [if_pos e2]
      linarith
    simp only [if_neg e2]
    by_cases e25 : j = 25
    · simp only [if_pos e25]
      linarith
    simp only [if_neg e25]
    by_cases e29 : j = 29
    · simp only [if_pos e29]
      linarith
    simp only [if_neg e29]
    by_cases e39 : j = 39
    · simp only [if_pos e39]
      linarith
    simp only [if_neg e39]
    by_cases e44 : j = 44
    · simp only [if_pos e44]
      linarith
    simp only [if_neg e44]
    ring

theorem literal_tail016_row_01
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 1 ∨ i.val = 25) :
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let F4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let J4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift G;
    let R4 : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) •
        (F4.conjTranspose * F4 -
          (1 / 16 : ℂ) • (J4.conjTranspose * J4)) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) •
        (1 : Matrix (Fin 24) (Fin 24) ℂ);
    let Ar : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases
          (fun b => (R4 a b).re) (fun b => -(R4 a b).im) c)
        (fun a => Fin.addCases
          (fun b => (R4 a b).im) (fun b => (R4 a b).re) c) r;
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      (64 * z ^ 2 * (1 - z ^ 2) ^ 2 *
        (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Ar i j := by
  intro h F4 J4 R4 Ar
  have hR : R4 = residual h := by
    simp only [R4, F4, J4, residual, mode, zero_smul, add_zero]
  have hA : Ar = realification h := by
    exact congrArg ((fun (R : Matrix (Fin 24) (Fin 24) ℂ) =>
      fun (r c : Fin (24+24)) => Fin.addCases
        (fun (a : Fin 24) => Fin.addCases
          (fun (b : Fin 24) => (R a b).re) (fun (b : Fin 24) => -(R a b).im) c)
        (fun (a : Fin 24) => Fin.addCases
          (fun (b : Fin 24) => (R a b).im) (fun (b : Fin 24) => (R a b).re) c) r) :
      Matrix (Fin 24) (Fin 24) ℂ → Matrix (Fin (24+24)) (Fin (24+24)) ℝ) hR
  rw [hA]
  exact literal_rows_reduced z hz0 hz1 i j hi

end Row01

theorem literal_tail016_row_00
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 0 ∨ i.val = 24) :
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let F4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let J4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift G;
    let R4 : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) •
        (F4.conjTranspose * F4 -
          (1 / 16 : ℂ) • (J4.conjTranspose * J4)) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) •
        (1 : Matrix (Fin 24) (Fin 24) ℂ);
    let Ar : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases
          (fun b => (R4 a b).re) (fun b => -(R4 a b).im) c)
        (fun a => Fin.addCases
          (fun b => (R4 a b).im) (fun b => (R4 a b).re) c) r;
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      (64 * z ^ 2 * (1 - z ^ 2) ^ 2 *
        (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Ar i j := by
  exact Row00.literal_tail016_row_00 z hz0 hz1 i j hi

theorem literal_tail016_row_01
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 1 ∨ i.val = 25) :
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let F4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let J4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift G;
    let R4 : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) •
        (F4.conjTranspose * F4 -
          (1 / 16 : ℂ) • (J4.conjTranspose * J4)) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) •
        (1 : Matrix (Fin 24) (Fin 24) ℂ);
    let Ar : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases
          (fun b => (R4 a b).re) (fun b => -(R4 a b).im) c)
        (fun a => Fin.addCases
          (fun b => (R4 a b).im) (fun b => (R4 a b).re) c) r;
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      (64 * z ^ 2 * (1 - z ^ 2) ^ 2 *
        (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Ar i j := by
  exact Row01.literal_tail016_row_01 z hz0 hz1 i j hi

end CPhysTail016Rows00_01Clearing240
