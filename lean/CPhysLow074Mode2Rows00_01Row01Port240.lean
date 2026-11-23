import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows00_01Row01Port240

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
theorem L_row_1 (k : Fin 24) : L 1 k = if k = 2 then (-1 : ℝ) else 0 := by
  fin_cases k <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff]
theorem L_row_2 (k : Fin 24) : L 2 k = if k = 1 then (1 : ℝ) else 0 := by
  fin_cases k <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff]
theorem G_row_1 (k : Fin 24) : G 1 k = if k = 2 then (-1 : ℝ) else 0 := by
  have h0 : KWCPhys363.j (slot 1) (slot k) = 0 := j_row_zero _
  simp [G, kr, h0, L_row_1]
theorem G_row_2 (k : Fin 24) : G 2 k = if k = 1 then (1 : ℝ) else 0 := by
  have h0 : KWCPhys363.j (slot 2) (slot k) = 0 := j_row_zero _
  simp [G, kr, h0, L_row_2]
theorem G_col_1 (k : Fin 24) : G k 1 = if k = 2 then (1 : ℝ) else 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.G_skew 1) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, G_row_1] at ht
  rw [ht]; split_ifs <;> norm_num
theorem L_col_1 (k : Fin 24) : L k 1 = if k = 2 then (1 : ℝ) else 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.L_skew 1) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, L_row_1] at ht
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

theorem c4_row (k : Fin 24) : C4 1 k = if k = 1 then 2 else 0 := by
  simp [C4, Matrix.mul_apply, base_T_1, base_T_5, base_T_6,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)
theorem c2_row (k : Fin 24) : C2 1 k = if k = 1 then 8 else 0 := by
  simp [C2, Matrix.mul_apply, base_Tx_1, base_Tt_1,
    base_T_1, base_T_5, base_Tt_5, base_Tt_6,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)
theorem c1_row (k : Fin 24) : C1 1 k =
    (if k = 15 then (-(16 / 3 : ℝ)) else 0) +
    (if k = 20 then (-(32 / 3 : ℝ)) else 0) := by
  simp [C1, Matrix.mul_apply, base_Y_1, base_X_1, base_L_19, base_Tx_10, base_Tt_10,
    base_Tx_19, base_Tx_20, base_L_12, base_L_4,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)
theorem c0_row (k : Fin 24) : C0 1 k =
    (if k = 1 then (16 : ℝ) else 0) + (if k = 5 then (-(32 / 3 : ℝ)) else 0) := by
  simp [C0, Matrix.mul_apply, base_Tt_1, base_X_1, base_Y_10, base_L_4, base_Tt_5,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem litN_row (h r : ℝ) (k : Fin 24) :
    ZPN209.litN h r 1 k =
      (r ^ 4 * 2 + r ^ 2 * h ^ 2 * 8 + h ^ 4 * 16) * (if k = 1 then (1 : ℝ) else 0) +
      (r * h ^ 3) * ((if k = 15 then (-(16 / 3 : ℝ)) else 0) +
        (if k = 20 then (-(32 / 3 : ℝ)) else 0)) +
      h ^ 4 * (if k = 5 then (-(32 / 3 : ℝ)) else 0) := by
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    c4_row, c2_row, c1_row, c0_row]
  split_ifs <;> ring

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

theorem mode2_row1 (v : ℝ) (k : Fin 24) : mode2 v 1 k =
    (if k = 1 then Complex.I * 2 else 0) + (if k = 2 then ((-(1 + v) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 1 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_1, L_row_1]
  rcases eq_or_ne k 2 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_1, L_row_1]; ring
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_1, L_row_1, h1, h2,
      Matrix.one_apply, Ne.symm h1]
theorem mode2_row2 (v : ℝ) (k : Fin 24) : mode2 v 2 k =
    (if k = 2 then Complex.I * 2 else 0) + (if k = 1 then ((1 + v : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 2 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_2, L_row_2]
  rcases eq_or_ne k 1 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_2, L_row_2]
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_2, L_row_2, h1, h2,
      Matrix.one_apply, Ne.symm h1]
theorem mode2_col1 (v : ℝ) (m : Fin 24) : mode2 v m 1 =
    (if m = 1 then Complex.I * 2 else 0) + (if m = 2 then ((1 + v : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne m 1 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_1, L_col_1]
  rcases eq_or_ne m 2 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_1, L_col_1]
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_1, L_col_1, h1, h2,
      Matrix.one_apply]
theorem Mn2_row1 (k : Fin 24) : Mn2 1 k =
    (if k = 1 then (2 : ℂ) else 0) + (if k = 2 then Complex.I else 0) := by
  rcases eq_or_ne k 1 with rfl | h1
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_1]
  rcases eq_or_ne k 2 with rfl | h2
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_1]
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_1, h1, h2,
      Matrix.one_apply, Ne.symm h1]
theorem Mn2_row2 (k : Fin 24) : Mn2 2 k =
    (if k = 2 then (2 : ℂ) else 0) + (if k = 1 then -Complex.I else 0) := by
  rcases eq_or_ne k 2 with rfl | h1
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_2]
  rcases eq_or_ne k 1 with rfl | h2
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_2]
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_2, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem gram_row1 (v : ℝ) (k : Fin 24) :
    ((mode2 v).conjTranspose * mode2 v) 1 k =
      (if k = 1 then ((4 + (1 + v) ^ 2 : ℝ) : ℂ) else 0) +
      (if k = 2 then ((4 * (1 + v) : ℝ) : ℂ) * Complex.I else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (1 : Fin 24) (2 : Fin 24) (by decide)]
  · simp only [Matrix.conjTranspose_apply, mode2_col1, mode2_row1, mode2_row2]
    rcases eq_or_ne k 1 with rfl | h1
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    rcases eq_or_ne k 2 with rfl | h2
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    · simp [h1, h2]
  · intro m hm
    simp [Matrix.conjTranspose_apply, mode2_col1, hm.1, hm.2]

theorem Mn2sq_row1 (k : Fin 24) : (Mn2 * Mn2) 1 k =
    (if k = 1 then (5 : ℂ) else 0) + (if k = 2 then 4 * Complex.I else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (1 : Fin 24) (2 : Fin 24) (by decide)]
  · simp only [Mn2_row1, Mn2_row2]
    rcases eq_or_ne k 1 with rfl | h1
    · simp; apply Complex.ext <;> simp <;> ring
    rcases eq_or_ne k 2 with rfl | h2
    · simp; ring
    · simp [h1, h2]
  · intro m hm
    simp [Mn2_row1, hm.1, hm.2]

noncomputable def rr (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 1 then (p h)⁻¹ * (4 + (1 + a h) ^ 2) +
      (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * 2 + (s h) ^ 2 * h ^ 2 * 8 + h ^ 4 * 16) +
      1 / (4 * h ^ 2) + 4 - h ^ 2 / p h * 5 else 0) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h * h ^ 3) * ((if k = 15 then (-(16 / 3 : ℝ)) else 0) +
      (if k = 20 then (-(32 / 3 : ℝ)) else 0)) + h ^ 4 * (if k = 5 then (-(32 / 3 : ℝ)) else 0))
noncomputable def ri (h : ℝ) (k : Fin 24) : ℝ :=
  if k = 2 then (p h)⁻¹ * (4 * (1 + a h)) + 2 - h ^ 2 / p h * 4 else 0

theorem resid_row1 (h : ℝ) (k : Fin 24) :
    resid h 1 k = ((rr h k : ℝ) : ℂ) + ((ri h k : ℝ) : ℂ) * Complex.I := by
  simp only [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_row1, Mn2_row1, Mn2sq_row1, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, rr, ri]
  rcases eq_or_ne k 1 with rfl | h1
  · simp; push_cast; ring
  rcases eq_or_ne k 2 with rfl | h2
  · simp; push_cast; ring
  · simp [h1, h2, Ne.symm h1]
    all_goals (split_ifs <;> push_cast <;> ring)

noncomputable def realify (A : Matrix (Fin 24) (Fin 24) ℂ) :
    Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
  Fin.addCases
    (fun a => Fin.addCases (fun b => (A a b).re) (fun b => -(A a b).im) c)
    (fun a => Fin.addCases (fun b => (A a b).im) (fun b => (A a b).re) c) r

theorem realify_LL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 1) (Fin.castAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row1]
  simp
theorem realify_LR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 1) (Fin.natAdd 24 k) = -ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row1]
  simp
theorem realify_RL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 1) (Fin.castAdd 24 k) = ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row1]
  simp
theorem realify_RR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 1) (Fin.natAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row1]
  simp

noncomputable def lam (z : ℝ) : ℝ :=
  16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2

theorem clear_diag (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 1 =
      B557.pev [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((1 : Fin 24) = 15) by decide, show ¬((1 : Fin 24) = 20) by decide,
    show ¬((1 : Fin 24) = 5) by decide, if_false]
  unfold a
  rw [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring
theorem clear_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 2 =
      B557.pev [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] z := by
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
theorem clear_off (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (c : ℝ) (k : Fin 24) (hk1 : k ≠ 1)
    (hc : c = (if k = 15 then (-(16 / 3 : ℝ)) else 0) + (if k = 20 then (-(32 / 3 : ℝ)) else 0))
    (e : ℝ) (he : e = (if k = 5 then (-(32 / 3 : ℝ)) else 0)) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      lam z * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ *
        ((s (2 * z / (1 + z ^ 2)) * (2 * z / (1 + z ^ 2)) ^ 3) * c +
          (2 * z / (1 + z ^ 2)) ^ 4 * e) := by
  simp only [rr, hk1, if_false, zero_add, hc, he]
  ring
theorem clear_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 5 =
      B557.pev [0, 0, 0, 0, -6144, 0, 0, 0, 12288, 0, 0, 0, -6144, 0, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 0 5 (by decide) (by simp) (-(32 / 3)) (by simp)]
  rw [chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring
theorem clear_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 15 =
      B557.pev [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 (-(16 / 3)) 15 (by decide) (by simp) 0 (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring
theorem clear_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 20 =
      B557.pev [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 (-(32 / 3)) 20 (by decide) (by simp) 0 (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring


theorem clear_row (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      (if k = 1 then B557.pev [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] z else 0) + (if k = 5 then B557.pev [0, 0, 0, 0, -6144, 0, 0, 0, 12288, 0, 0, 0, -6144, 0, 0, 0, 0] z else 0) +
      (if k = 15 then B557.pev [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] z else 0) + (if k = 20 then B557.pev [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] z else 0) := by
  rcases eq_or_ne k 1 with rfl | h1
  · rw [clear_diag z hz0 hz1]; simp
  rcases eq_or_ne k 5 with rfl | h5
  · rw [clear_5 z hz0 hz1]; simp
  rcases eq_or_ne k 15 with rfl | h15
  · rw [clear_15 z hz0 hz1]; simp
  rcases eq_or_ne k 20 with rfl | h20
  · rw [clear_20 z hz0 hz1]; simp
  simp [rr, h1, h5, h15, h20]
theorem clear_row_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * ri (2 * z / (1 + z ^ 2)) k = (if k = 2 then B557.pev [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] z else 0) := by
  rcases eq_or_ne k 2 with rfl | h2
  · rw [clear_im z hz0 hz1]; simp
  simp [ri, h2]

noncomputable def idxL : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]
noncomputable def tabL : Fin 8 → B557.Raw3 := ![B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7]
noncomputable def qmat (z : ℝ) : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
  ∑ b : Fin 8, if i.val ∈ idxL b ∧ j.val ∈ idxL b then
    B557.pev (B557.pget (tabL b) ((idxL b).idxOf i.val) ((idxL b).idxOf j.val)) z
  else 0

theorem qg1_0 : B557.pget B074.Q_n2g1 0 0 = [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] := by
  decide +kernel

theorem qg1_1 : B557.pget B074.Q_n2g1 0 1 = [0, 0, 0, 0, -6144, 0, 0, 0, 12288, 0, 0, 0, -6144, 0, 0, 0, 0] := by
  decide +kernel

theorem qg1_2 : B557.pget B074.Q_n2g1 0 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg1_3 : B557.pget B074.Q_n2g1 0 3 = [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] := by
  decide +kernel

theorem qg1_4 : B557.pget B074.Q_n2g1 0 4 = [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] := by
  decide +kernel

theorem qg1_5 : B557.pget B074.Q_n2g1 0 5 = [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] := by
  decide +kernel

theorem qg1_6 : B557.pget B074.Q_n2g1 0 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg1_7 : B557.pget B074.Q_n2g1 0 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg1_8 : B557.pget B074.Q_n2g1 0 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg1_9 : B557.pget B074.Q_n2g1 0 9 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg2_0 : B557.pget B074.Q_n2g2 5 0 = [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] := by
  decide +kernel

theorem qg2_1 : B557.pget B074.Q_n2g2 5 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg2_2 : B557.pget B074.Q_n2g2 5 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg2_3 : B557.pget B074.Q_n2g2 5 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg2_4 : B557.pget B074.Q_n2g2 5 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg2_5 : B557.pget B074.Q_n2g2 5 5 = [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] := by
  decide +kernel

theorem qg2_6 : B557.pget B074.Q_n2g2 5 6 = [0, 0, 0, 0, -6144, 0, 0, 0, 12288, 0, 0, 0, -6144, 0, 0, 0, 0] := by
  decide +kernel

theorem qg2_7 : B557.pget B074.Q_n2g2 5 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg2_8 : B557.pget B074.Q_n2g2 5 8 = [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] := by
  decide +kernel

theorem qg2_9 : B557.pget B074.Q_n2g2 5 9 = [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] := by
  decide +kernel

set_option maxHeartbeats 800000 in
theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 1) (Fin.castAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg1_0, qg1_1, qg1_2, qg1_3, qg1_4, qg1_5, qg1_6, qg1_7, qg1_8, qg1_9] <;> ring

set_option maxHeartbeats 800000 in
theorem quad_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 1) (Fin.natAdd 24 k) = -(lam z * ri (2 * z / (1 + z ^ 2)) k) := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg1_0, qg1_1, qg1_2, qg1_3, qg1_4, qg1_5, qg1_6, qg1_7, qg1_8, qg1_9] <;> ring

set_option maxHeartbeats 800000 in
theorem quad_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 1) (Fin.castAdd 24 k) = lam z * ri (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg2_0, qg2_1, qg2_2, qg2_3, qg2_4, qg2_5, qg2_6, qg2_7, qg2_8, qg2_9] <;> ring

set_option maxHeartbeats 800000 in
theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 1) (Fin.natAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg2_0, qg2_1, qg2_2, qg2_3, qg2_4, qg2_5, qg2_6, qg2_7, qg2_8, qg2_9] <;> ring


end CPhysLow074Mode2Rows00_01Row01Port240
