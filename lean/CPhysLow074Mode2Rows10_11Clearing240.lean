import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows10_11Clearing240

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


theorem slot_0 : slot (0 : Fin 24) = 0 := rfl
theorem slot_1 : slot (1 : Fin 24) = 0 := rfl
theorem slot_2 : slot (2 : Fin 24) = 0 := rfl
theorem slot_3 : slot (3 : Fin 24) = 1 := rfl
theorem slot_4 : slot (4 : Fin 24) = 1 := rfl
theorem slot_5 : slot (5 : Fin 24) = 1 := rfl
theorem slot_6 : slot (6 : Fin 24) = 2 := rfl
theorem slot_7 : slot (7 : Fin 24) = 2 := rfl
theorem slot_8 : slot (8 : Fin 24) = 2 := rfl
theorem slot_9 : slot (9 : Fin 24) = 3 := rfl
theorem slot_10 : slot (10 : Fin 24) = 3 := rfl
theorem slot_11 : slot (11 : Fin 24) = 3 := rfl
theorem slot_12 : slot (12 : Fin 24) = 4 := rfl
theorem slot_13 : slot (13 : Fin 24) = 4 := rfl
theorem slot_14 : slot (14 : Fin 24) = 4 := rfl
theorem slot_15 : slot (15 : Fin 24) = 5 := rfl
theorem slot_16 : slot (16 : Fin 24) = 5 := rfl
theorem slot_17 : slot (17 : Fin 24) = 5 := rfl
theorem slot_18 : slot (18 : Fin 24) = 6 := rfl
theorem slot_19 : slot (19 : Fin 24) = 6 := rfl
theorem slot_20 : slot (20 : Fin 24) = 6 := rfl
theorem slot_21 : slot (21 : Fin 24) = 7 := rfl
theorem slot_22 : slot (22 : Fin 24) = 7 := rfl
theorem slot_23 : slot (23 : Fin 24) = 7 := rfl
theorem fibre_0 : fibre (0 : Fin 24) = 0 := rfl
theorem fibre_1 : fibre (1 : Fin 24) = 1 := rfl
theorem fibre_2 : fibre (2 : Fin 24) = 2 := rfl
theorem fibre_3 : fibre (3 : Fin 24) = 0 := rfl
theorem fibre_4 : fibre (4 : Fin 24) = 1 := rfl
theorem fibre_5 : fibre (5 : Fin 24) = 2 := rfl
theorem fibre_6 : fibre (6 : Fin 24) = 0 := rfl
theorem fibre_7 : fibre (7 : Fin 24) = 1 := rfl
theorem fibre_8 : fibre (8 : Fin 24) = 2 := rfl
theorem fibre_9 : fibre (9 : Fin 24) = 0 := rfl
theorem fibre_10 : fibre (10 : Fin 24) = 1 := rfl
theorem fibre_11 : fibre (11 : Fin 24) = 2 := rfl
theorem fibre_12 : fibre (12 : Fin 24) = 0 := rfl
theorem fibre_13 : fibre (13 : Fin 24) = 1 := rfl
theorem fibre_14 : fibre (14 : Fin 24) = 2 := rfl
theorem fibre_15 : fibre (15 : Fin 24) = 0 := rfl
theorem fibre_16 : fibre (16 : Fin 24) = 1 := rfl
theorem fibre_17 : fibre (17 : Fin 24) = 2 := rfl
theorem fibre_18 : fibre (18 : Fin 24) = 0 := rfl
theorem fibre_19 : fibre (19 : Fin 24) = 1 := rfl
theorem fibre_20 : fibre (20 : Fin 24) = 2 := rfl
theorem fibre_21 : fibre (21 : Fin 24) = 0 := rfl
theorem fibre_22 : fibre (22 : Fin 24) = 1 := rfl
theorem fibre_23 : fibre (23 : Fin 24) = 2 := rfl

namespace R10

theorem j_row3 (m : Fin 8) : KWCPhys363.j 3 m = (if m = 6 then (-1 : ℝ) else 0) := by
  fin_cases m <;>
    simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

theorem j_row6 (m : Fin 8) : KWCPhys363.j 6 m = (if m = 3 then (1 : ℝ) else 0) := by
  fin_cases m <;>
    simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

theorem L_row10 (k : Fin 24) : L 10 k = (if k = 11 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [G, L, kr, KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, slot, fibre, adT, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row10 (k : Fin 24) : G 10 k = (if k = 11 then (-1 : ℝ) else 0) + (if k = 19 then (-1 : ℝ) else 0) := by
  fin_cases k <;> simp [G, kr, L_row10, j_row3, slot_0, slot_1, slot_2, slot_3, slot_4, slot_5, slot_6, slot_7, slot_8, slot_9, slot_10, slot_11, slot_12, slot_13, slot_14, slot_15, slot_16, slot_17, slot_18, slot_19, slot_20, slot_21, slot_22, slot_23, fibre_0, fibre_1, fibre_2, fibre_3, fibre_4, fibre_5, fibre_6, fibre_7, fibre_8, fibre_9, fibre_10, fibre_11, fibre_12, fibre_13, fibre_14, fibre_15, fibre_16, fibre_17, fibre_18, fibre_19, fibre_20, fibre_21, fibre_22, fibre_23, Matrix.one_apply, Matrix.add_apply]

theorem L_row11 (k : Fin 24) : L 11 k = (if k = 10 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [G, L, kr, KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, slot, fibre, adT, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row11 (k : Fin 24) : G 11 k = (if k = 10 then (1 : ℝ) else 0) + (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> simp [G, kr, L_row11, j_row3, slot_0, slot_1, slot_2, slot_3, slot_4, slot_5, slot_6, slot_7, slot_8, slot_9, slot_10, slot_11, slot_12, slot_13, slot_14, slot_15, slot_16, slot_17, slot_18, slot_19, slot_20, slot_21, slot_22, slot_23, fibre_0, fibre_1, fibre_2, fibre_3, fibre_4, fibre_5, fibre_6, fibre_7, fibre_8, fibre_9, fibre_10, fibre_11, fibre_12, fibre_13, fibre_14, fibre_15, fibre_16, fibre_17, fibre_18, fibre_19, fibre_20, fibre_21, fibre_22, fibre_23, Matrix.one_apply, Matrix.add_apply]

theorem L_row19 (k : Fin 24) : L 19 k = (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [G, L, kr, KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, slot, fibre, adT, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row19 (k : Fin 24) : G 19 k = (if k = 10 then (1 : ℝ) else 0) + (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> simp [G, kr, L_row19, j_row6, slot_0, slot_1, slot_2, slot_3, slot_4, slot_5, slot_6, slot_7, slot_8, slot_9, slot_10, slot_11, slot_12, slot_13, slot_14, slot_15, slot_16, slot_17, slot_18, slot_19, slot_20, slot_21, slot_22, slot_23, fibre_0, fibre_1, fibre_2, fibre_3, fibre_4, fibre_5, fibre_6, fibre_7, fibre_8, fibre_9, fibre_10, fibre_11, fibre_12, fibre_13, fibre_14, fibre_15, fibre_16, fibre_17, fibre_18, fibre_19, fibre_20, fibre_21, fibre_22, fibre_23, Matrix.one_apply, Matrix.add_apply]

theorem G_col (k : Fin 24) : G k 10 = (if k = 11 then (1 : ℝ) else 0) + (if k = 19 then (1 : ℝ) else 0) := by
  have ht := congrFun (congrFun KWCPhysFrame007.G_skew 10) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, G_row10] at ht
  rw [ht]; split_ifs <;> norm_num

theorem L_col (k : Fin 24) : L k 10 = (if k = 11 then (1 : ℝ) else 0) := by
  have ht := congrFun (congrFun KWCPhysFrame007.L_skew 10) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, L_row10] at ht
  rw [ht]; split_ifs <;> norm_num

theorem base_L_4 (k : Fin 24) : L 4 k = (if k = 5 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_19 (k : Fin 24) : L 19 k = (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_21 (k : Fin 24) : L 21 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_10 (k : Fin 24) : T 10 k = (if k = 15 then (1 : ℝ) else 0) + (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_15 (k : Fin 24) : T 15 k = (if k = 10 then (1 : ℝ) else 0) + (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_20 (k : Fin 24) : T 20 k = (if k = 10 then (-1 : ℝ) else 0) + (if k = 15 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_1 (k : Fin 24) : Tt 1 k = (if k = 5 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_10 (k : Fin 24) : Tt 10 k = (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_15 (k : Fin 24) : Tt 15 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_20 (k : Fin 24) : Tt 20 k = (if k = 10 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_1 (k : Fin 24) : Tx 1 k = (if k = 6 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_4 (k : Fin 24) : Tx 4 k = (if k = 21 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_5 (k : Fin 24) : Tx 5 k = (if k = 6 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_10 (k : Fin 24) : Tx 10 k = (if k = 15 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_10 (k : Fin 24) : X 10 k = (if k = 1 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_1 (k : Fin 24) : Y 1 k = (if k = 19 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_10 (k : Fin 24) : Y 10 k = (if k = 4 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 10 k =
    (if k = 10 then (2 : ℝ) else 0) + (if k = 15 then (2 : ℝ) else 0) + (if k = 20 then (-2 : ℝ) else 0) := by
  simp [C4, Matrix.mul_apply, base_L_4, base_L_19, base_L_21, base_T_10, base_T_15, base_T_20, base_Tt_1, base_Tt_10, base_Tt_15, base_Tt_20, base_Tx_1, base_Tx_4, base_Tx_5, base_Tx_10, base_X_10, base_Y_1, base_Y_10,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c2_row (k : Fin 24) : C2 10 k =
    (if k = 10 then (8 : ℝ) else 0) + (if k = 15 then (8 : ℝ) else 0) := by
  simp [C2, Matrix.mul_apply, base_L_4, base_L_19, base_L_21, base_T_10, base_T_15, base_T_20, base_Tt_1, base_Tt_10, base_Tt_15, base_Tt_20, base_Tx_1, base_Tx_4, base_Tx_5, base_Tx_10, base_X_10, base_Y_1, base_Y_10,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c1_row (k : Fin 24) : C1 10 k =
    (if k = 5 then (32 / 3 : ℝ) else 0) := by
  simp [C1, Matrix.mul_apply, base_L_4, base_L_19, base_L_21, base_T_10, base_T_15, base_T_20, base_Tt_1, base_Tt_10, base_Tt_15, base_Tt_20, base_Tx_1, base_Tx_4, base_Tx_5, base_Tx_10, base_X_10, base_Y_1, base_Y_10,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c0_row (k : Fin 24) : C0 10 k =
    (if k = 10 then (16 : ℝ) else 0) + (if k = 20 then (-(32 / 3 : ℝ)) else 0) := by
  simp [C0, Matrix.mul_apply, base_L_4, base_L_19, base_L_21, base_T_10, base_T_15, base_T_20, base_Tt_1, base_Tt_10, base_Tt_15, base_Tt_20, base_Tx_1, base_Tx_4, base_Tx_5, base_Tx_10, base_X_10, base_Y_1, base_Y_10,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem litN_row (h r : ℝ) (k : Fin 24) :
    ZPN209.litN h r 10 k =
      r ^ 4 * ((if k = 10 then (2 : ℝ) else 0) + (if k = 15 then (2 : ℝ) else 0) + (if k = 20 then (-2 : ℝ) else 0)) + (r ^ 2 * h ^ 2) * ((if k = 10 then (8 : ℝ) else 0) + (if k = 15 then (8 : ℝ) else 0)) +
      (r * h ^ 3) * ((if k = 5 then (32 / 3 : ℝ) else 0)) + h ^ 4 * ((if k = 10 then (16 : ℝ) else 0) + (if k = 20 then (-(32 / 3 : ℝ)) else 0)) := by
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c4_row, c2_row, c1_row, c0_row]

theorem qg10_0 : B557.pget B074.Q_n2g1 2 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg10_1 : B557.pget B074.Q_n2g1 2 1 = [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] := by
  decide +kernel

theorem qg10_2 : B557.pget B074.Q_n2g1 2 2 = [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] := by
  decide +kernel

theorem qg10_3 : B557.pget B074.Q_n2g1 2 3 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by
  decide +kernel

theorem qg10_4 : B557.pget B074.Q_n2g1 2 4 = [-72, 0, 576, 0, -5856, 0, -1088, 0, 12880, 0, -1088, 0, -5856, 0, 576, 0, -72] := by
  decide +kernel

theorem qg10_5 : B557.pget B074.Q_n2g1 2 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg10_6 : B557.pget B074.Q_n2g1 2 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg10_7 : B557.pget B074.Q_n2g1 2 7 = [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] := by
  decide +kernel

theorem qg10_8 : B557.pget B074.Q_n2g1 2 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg10_9 : B557.pget B074.Q_n2g1 2 9 = [0, 0, -864, 0, -4032, 0, -672, 0, 11136, 0, -672, 0, -4032, 0, -864, 0, 0] := by
  decide +kernel

theorem quad_10_castAdd (z : ℝ) (k : Fin 24) :
    qmat z (Fin.castAdd 24 10) (Fin.castAdd 24 k) =
      (if k = 5 then B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z else 0) +
      (if k = 10 then B557.pev [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] z else 0) +
      (if k = 15 then B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z else 0) +
      (if k = 20 then B557.pev [-72, 0, 576, 0, -5856, 0, -1088, 0, 12880, 0, -1088, 0, -5856, 0, 576, 0, -72] z else 0) := by
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg10_0, qg10_1, qg10_2, qg10_3, qg10_4, qg10_5, qg10_6, qg10_7, qg10_8, qg10_9] <;> simp [B557.pev]

theorem quad_10_natAdd (z : ℝ) (k : Fin 24) :
    qmat z (Fin.castAdd 24 10) (Fin.natAdd 24 k) =
      (if k = 11 then B557.pev [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] z else 0) +
      (if k = 19 then B557.pev [0, 0, -864, 0, -4032, 0, -672, 0, 11136, 0, -672, 0, -4032, 0, -864, 0, 0] z else 0) := by
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg10_0, qg10_1, qg10_2, qg10_3, qg10_4, qg10_5, qg10_6, qg10_7, qg10_8, qg10_9] <;> simp [B557.pev]

theorem qg34_0 : B557.pget B074.Q_n2g2 7 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg34_1 : B557.pget B074.Q_n2g2 7 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg34_2 : B557.pget B074.Q_n2g2 7 2 = [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] := by
  decide +kernel

theorem qg34_3 : B557.pget B074.Q_n2g2 7 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg34_4 : B557.pget B074.Q_n2g2 7 4 = [0, 0, 864, 0, 4032, 0, 672, 0, -11136, 0, 672, 0, 4032, 0, 864, 0, 0] := by
  decide +kernel

theorem qg34_5 : B557.pget B074.Q_n2g2 7 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg34_6 : B557.pget B074.Q_n2g2 7 6 = [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] := by
  decide +kernel

theorem qg34_7 : B557.pget B074.Q_n2g2 7 7 = [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] := by
  decide +kernel

theorem qg34_8 : B557.pget B074.Q_n2g2 7 8 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by
  decide +kernel

theorem qg34_9 : B557.pget B074.Q_n2g2 7 9 = [-72, 0, 576, 0, -5856, 0, -1088, 0, 12880, 0, -1088, 0, -5856, 0, 576, 0, -72] := by
  decide +kernel

theorem quad_34_castAdd (z : ℝ) (k : Fin 24) :
    qmat z (Fin.natAdd 24 10) (Fin.castAdd 24 k) =
      (if k = 11 then B557.pev [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] z else 0) +
      (if k = 19 then B557.pev [0, 0, 864, 0, 4032, 0, 672, 0, -11136, 0, 672, 0, 4032, 0, 864, 0, 0] z else 0) := by
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg34_0, qg34_1, qg34_2, qg34_3, qg34_4, qg34_5, qg34_6, qg34_7, qg34_8, qg34_9] <;> simp [B557.pev]

theorem quad_34_natAdd (z : ℝ) (k : Fin 24) :
    qmat z (Fin.natAdd 24 10) (Fin.natAdd 24 k) =
      (if k = 5 then B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z else 0) +
      (if k = 10 then B557.pev [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] z else 0) +
      (if k = 15 then B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z else 0) +
      (if k = 20 then B557.pev [-72, 0, 576, 0, -5856, 0, -1088, 0, 12880, 0, -1088, 0, -5856, 0, 576, 0, -72] z else 0) := by
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg34_0, qg34_1, qg34_2, qg34_3, qg34_4, qg34_5, qg34_6, qg34_7, qg34_8, qg34_9] <;> simp [B557.pev]

end R10

namespace R11

theorem j_row3 (m : Fin 8) : KWCPhys363.j 3 m = (if m = 6 then (-1 : ℝ) else 0) := by
  fin_cases m <;>
    simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

theorem j_row6 (m : Fin 8) : KWCPhys363.j 6 m = (if m = 3 then (1 : ℝ) else 0) := by
  fin_cases m <;>
    simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

theorem L_row10 (k : Fin 24) : L 10 k = (if k = 11 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [G, L, kr, KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, slot, fibre, adT, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row10 (k : Fin 24) : G 10 k = (if k = 11 then (-1 : ℝ) else 0) + (if k = 19 then (-1 : ℝ) else 0) := by
  fin_cases k <;> simp [G, kr, L_row10, j_row3, slot_0, slot_1, slot_2, slot_3, slot_4, slot_5, slot_6, slot_7, slot_8, slot_9, slot_10, slot_11, slot_12, slot_13, slot_14, slot_15, slot_16, slot_17, slot_18, slot_19, slot_20, slot_21, slot_22, slot_23, fibre_0, fibre_1, fibre_2, fibre_3, fibre_4, fibre_5, fibre_6, fibre_7, fibre_8, fibre_9, fibre_10, fibre_11, fibre_12, fibre_13, fibre_14, fibre_15, fibre_16, fibre_17, fibre_18, fibre_19, fibre_20, fibre_21, fibre_22, fibre_23, Matrix.one_apply, Matrix.add_apply]

theorem L_row11 (k : Fin 24) : L 11 k = (if k = 10 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [G, L, kr, KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, slot, fibre, adT, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row11 (k : Fin 24) : G 11 k = (if k = 10 then (1 : ℝ) else 0) + (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> simp [G, kr, L_row11, j_row3, slot_0, slot_1, slot_2, slot_3, slot_4, slot_5, slot_6, slot_7, slot_8, slot_9, slot_10, slot_11, slot_12, slot_13, slot_14, slot_15, slot_16, slot_17, slot_18, slot_19, slot_20, slot_21, slot_22, slot_23, fibre_0, fibre_1, fibre_2, fibre_3, fibre_4, fibre_5, fibre_6, fibre_7, fibre_8, fibre_9, fibre_10, fibre_11, fibre_12, fibre_13, fibre_14, fibre_15, fibre_16, fibre_17, fibre_18, fibre_19, fibre_20, fibre_21, fibre_22, fibre_23, Matrix.one_apply, Matrix.add_apply]

theorem L_row20 (k : Fin 24) : L 20 k = (if k = 19 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [G, L, kr, KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, slot, fibre, adT, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row20 (k : Fin 24) : G 20 k = (if k = 11 then (1 : ℝ) else 0) + (if k = 19 then (1 : ℝ) else 0) := by
  fin_cases k <;> simp [G, kr, L_row20, j_row6, slot_0, slot_1, slot_2, slot_3, slot_4, slot_5, slot_6, slot_7, slot_8, slot_9, slot_10, slot_11, slot_12, slot_13, slot_14, slot_15, slot_16, slot_17, slot_18, slot_19, slot_20, slot_21, slot_22, slot_23, fibre_0, fibre_1, fibre_2, fibre_3, fibre_4, fibre_5, fibre_6, fibre_7, fibre_8, fibre_9, fibre_10, fibre_11, fibre_12, fibre_13, fibre_14, fibre_15, fibre_16, fibre_17, fibre_18, fibre_19, fibre_20, fibre_21, fibre_22, fibre_23, Matrix.one_apply, Matrix.add_apply]

theorem G_col (k : Fin 24) : G k 11 = (if k = 10 then (-1 : ℝ) else 0) + (if k = 20 then (1 : ℝ) else 0) := by
  have ht := congrFun (congrFun KWCPhysFrame007.G_skew 11) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, G_row11] at ht
  rw [ht]; split_ifs <;> norm_num

theorem L_col (k : Fin 24) : L k 11 = (if k = 10 then (-1 : ℝ) else 0) := by
  have ht := congrFun (congrFun KWCPhysFrame007.L_skew 11) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, L_row11] at ht
  rw [ht]; split_ifs <;> norm_num

theorem base_L_5 (k : Fin 24) : L 5 k = (if k = 4 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_6 (k : Fin 24) : L 6 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_20 (k : Fin 24) : L 20 k = (if k = 19 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_11 (k : Fin 24) : T 11 k = (if k = 12 then (-1 : ℝ) else 0) + (if k = 19 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_12 (k : Fin 24) : T 12 k = (if k = 11 then (-1 : ℝ) else 0) + (if k = 19 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_19 (k : Fin 24) : T 19 k = (if k = 11 then (1 : ℝ) else 0) + (if k = 12 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_2 (k : Fin 24) : Tt 2 k = (if k = 4 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_11 (k : Fin 24) : Tt 11 k = (if k = 19 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_12 (k : Fin 24) : Tt 12 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_19 (k : Fin 24) : Tt 19 k = (if k = 11 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_2 (k : Fin 24) : Tx 2 k = (if k = 21 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_4 (k : Fin 24) : Tx 4 k = (if k = 21 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_5 (k : Fin 24) : Tx 5 k = (if k = 6 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_11 (k : Fin 24) : Tx 11 k = (if k = 12 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_11 (k : Fin 24) : X 11 k = (if k = 2 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_2 (k : Fin 24) : Y 2 k = (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_11 (k : Fin 24) : Y 11 k = (if k = 5 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 11 k =
    (if k = 11 then (2 : ℝ) else 0) + (if k = 12 then (-2 : ℝ) else 0) + (if k = 19 then (2 : ℝ) else 0) := by
  simp [C4, Matrix.mul_apply, base_L_5, base_L_6, base_L_20, base_T_11, base_T_12, base_T_19, base_Tt_2, base_Tt_11, base_Tt_12, base_Tt_19, base_Tx_2, base_Tx_4, base_Tx_5, base_Tx_11, base_X_11, base_Y_2, base_Y_11,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c2_row (k : Fin 24) : C2 11 k =
    (if k = 11 then (8 : ℝ) else 0) + (if k = 12 then (-8 : ℝ) else 0) := by
  simp [C2, Matrix.mul_apply, base_L_5, base_L_6, base_L_20, base_T_11, base_T_12, base_T_19, base_Tt_2, base_Tt_11, base_Tt_12, base_Tt_19, base_Tx_2, base_Tx_4, base_Tx_5, base_Tx_11, base_X_11, base_Y_2, base_Y_11,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c1_row (k : Fin 24) : C1 11 k =
    (if k = 4 then (-(32 / 3 : ℝ)) else 0) := by
  simp [C1, Matrix.mul_apply, base_L_5, base_L_6, base_L_20, base_T_11, base_T_12, base_T_19, base_Tt_2, base_Tt_11, base_Tt_12, base_Tt_19, base_Tx_2, base_Tx_4, base_Tx_5, base_Tx_11, base_X_11, base_Y_2, base_Y_11,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c0_row (k : Fin 24) : C0 11 k =
    (if k = 11 then (16 : ℝ) else 0) + (if k = 19 then (32 / 3 : ℝ) else 0) := by
  simp [C0, Matrix.mul_apply, base_L_5, base_L_6, base_L_20, base_T_11, base_T_12, base_T_19, base_Tt_2, base_Tt_11, base_Tt_12, base_Tt_19, base_Tx_2, base_Tx_4, base_Tx_5, base_Tx_11, base_X_11, base_Y_2, base_Y_11,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem litN_row (h r : ℝ) (k : Fin 24) :
    ZPN209.litN h r 11 k =
      r ^ 4 * ((if k = 11 then (2 : ℝ) else 0) + (if k = 12 then (-2 : ℝ) else 0) + (if k = 19 then (2 : ℝ) else 0)) + (r ^ 2 * h ^ 2) * ((if k = 11 then (8 : ℝ) else 0) + (if k = 12 then (-8 : ℝ) else 0)) +
      (r * h ^ 3) * ((if k = 4 then (-(32 / 3 : ℝ)) else 0)) + h ^ 4 * ((if k = 11 then (16 : ℝ) else 0) + (if k = 19 then (32 / 3 : ℝ) else 0)) := by
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c4_row, c2_row, c1_row, c0_row]

theorem qg11_0 : B557.pget B074.Q_n2g2 2 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg11_1 : B557.pget B074.Q_n2g2 2 1 = [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] := by
  decide +kernel

theorem qg11_2 : B557.pget B074.Q_n2g2 2 2 = [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] := by
  decide +kernel

theorem qg11_3 : B557.pget B074.Q_n2g2 2 3 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by
  decide +kernel

theorem qg11_4 : B557.pget B074.Q_n2g2 2 4 = [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] := by
  decide +kernel

theorem qg11_5 : B557.pget B074.Q_n2g2 2 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg11_6 : B557.pget B074.Q_n2g2 2 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg11_7 : B557.pget B074.Q_n2g2 2 7 = [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] := by
  decide +kernel

theorem qg11_8 : B557.pget B074.Q_n2g2 2 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg11_9 : B557.pget B074.Q_n2g2 2 9 = [0, 0, -864, 0, -4032, 0, -672, 0, 11136, 0, -672, 0, -4032, 0, -864, 0, 0] := by
  decide +kernel

theorem quad_11_castAdd (z : ℝ) (k : Fin 24) :
    qmat z (Fin.castAdd 24 11) (Fin.castAdd 24 k) =
      (if k = 4 then B557.pev [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] z else 0) +
      (if k = 11 then B557.pev [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] z else 0) +
      (if k = 12 then B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z else 0) +
      (if k = 19 then B557.pev [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] z else 0) := by
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg11_0, qg11_1, qg11_2, qg11_3, qg11_4, qg11_5, qg11_6, qg11_7, qg11_8, qg11_9] <;> simp [B557.pev]

theorem quad_11_natAdd (z : ℝ) (k : Fin 24) :
    qmat z (Fin.castAdd 24 11) (Fin.natAdd 24 k) =
      (if k = 10 then B557.pev [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] z else 0) +
      (if k = 20 then B557.pev [0, 0, -864, 0, -4032, 0, -672, 0, 11136, 0, -672, 0, -4032, 0, -864, 0, 0] z else 0) := by
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg11_0, qg11_1, qg11_2, qg11_3, qg11_4, qg11_5, qg11_6, qg11_7, qg11_8, qg11_9] <;> simp [B557.pev]

theorem qg35_0 : B557.pget B074.Q_n2g1 7 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg35_1 : B557.pget B074.Q_n2g1 7 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg35_2 : B557.pget B074.Q_n2g1 7 2 = [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] := by
  decide +kernel

theorem qg35_3 : B557.pget B074.Q_n2g1 7 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg35_4 : B557.pget B074.Q_n2g1 7 4 = [0, 0, 864, 0, 4032, 0, 672, 0, -11136, 0, 672, 0, 4032, 0, 864, 0, 0] := by
  decide +kernel

theorem qg35_5 : B557.pget B074.Q_n2g1 7 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg35_6 : B557.pget B074.Q_n2g1 7 6 = [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] := by
  decide +kernel

theorem qg35_7 : B557.pget B074.Q_n2g1 7 7 = [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] := by
  decide +kernel

theorem qg35_8 : B557.pget B074.Q_n2g1 7 8 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by
  decide +kernel

theorem qg35_9 : B557.pget B074.Q_n2g1 7 9 = [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] := by
  decide +kernel

theorem quad_35_castAdd (z : ℝ) (k : Fin 24) :
    qmat z (Fin.natAdd 24 11) (Fin.castAdd 24 k) =
      (if k = 10 then B557.pev [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] z else 0) +
      (if k = 20 then B557.pev [0, 0, 864, 0, 4032, 0, 672, 0, -11136, 0, 672, 0, 4032, 0, 864, 0, 0] z else 0) := by
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg35_0, qg35_1, qg35_2, qg35_3, qg35_4, qg35_5, qg35_6, qg35_7, qg35_8, qg35_9] <;> simp [B557.pev]

theorem quad_35_natAdd (z : ℝ) (k : Fin 24) :
    qmat z (Fin.natAdd 24 11) (Fin.natAdd 24 k) =
      (if k = 4 then B557.pev [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] z else 0) +
      (if k = 11 then B557.pev [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] z else 0) +
      (if k = 12 then B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z else 0) +
      (if k = 19 then B557.pev [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] z else 0) := by
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg35_0, qg35_1, qg35_2, qg35_3, qg35_4, qg35_5, qg35_6, qg35_7, qg35_8, qg35_9] <;> simp [B557.pev]

end R11

theorem mode2_apply (v : ℝ) (m k : Fin 24) :
    mode2 v m k = (if m = k then Complex.I * 2 else 0) + ((G m k + v * L m k : ℝ) : ℂ) := by
  simp only [mode2, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  split_ifs <;> push_cast <;> ring

theorem Mn2_apply (m k : Fin 24) :
    Mn2 m k = (if m = k then (2 : ℂ) else 0) - Complex.I * ((G m k : ℝ) : ℂ) := by
  simp only [Mn2, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  split_ifs <;> ring

namespace R10

theorem gram_row (v : ℝ) (k : Fin 24) :
    ((mode2 v).conjTranspose * mode2 v) 10 k =
      star (mode2 v 10 10) * mode2 v 10 k + star (mode2 v 11 10) * mode2 v 11 k + star (mode2 v 19 10) * mode2 v 19 k := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({10, 11, 19} : Finset (Fin 24)))]
  · simp [Finset.sum_insert, Matrix.conjTranspose_apply, add_assoc]
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [Matrix.conjTranspose_apply, mode2_apply, G_col, L_col, hm]

theorem Mn2sq_row (k : Fin 24) :
    (Mn2 * Mn2) 10 k = Mn2 10 10 * Mn2 10 k + Mn2 10 11 * Mn2 11 k + Mn2 10 19 * Mn2 19 k := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({10, 11, 19} : Finset (Fin 24)))]
  · simp [Finset.sum_insert, add_assoc]
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [Mn2_apply, G_row10, hm, Ne.symm hm.1, Ne.symm hm.2.1, Ne.symm hm.2.2]

noncomputable def rr (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 5 then ((32 : ℝ) / 3) * (h ^ 2 * (q h) ^ 2)⁻¹ * (s h) * h ^ 3 else 0) +
  (if k = 10 then (1 : ℝ) * (p h)⁻¹ * (a h) ^ 2 + (2 : ℝ) * (p h)⁻¹ * (a h) + (-6 : ℝ) * (p h)⁻¹ * h ^ 2 + (6 : ℝ) * (p h)⁻¹ + (2 : ℝ) * (h ^ 2 * (q h) ^ 2)⁻¹ * (s h) ^ 4 + (8 : ℝ) * (h ^ 2 * (q h) ^ 2)⁻¹ * (s h) ^ 2 * h ^ 2 + (16 : ℝ) * (h ^ 2 * (q h) ^ 2)⁻¹ * h ^ 4 + (1 : ℝ) * (1 / (4 * h ^ 2)) + (4 : ℝ) else 0) +
  (if k = 15 then (2 : ℝ) * (h ^ 2 * (q h) ^ 2)⁻¹ * (s h) ^ 4 + (8 : ℝ) * (h ^ 2 * (q h) ^ 2)⁻¹ * (s h) ^ 2 * h ^ 2 else 0) +
  (if k = 20 then (-2 : ℝ) * (p h)⁻¹ * (a h) + (2 : ℝ) * (p h)⁻¹ * h ^ 2 + (-2 : ℝ) * (p h)⁻¹ + (-2 : ℝ) * (h ^ 2 * (q h) ^ 2)⁻¹ * (s h) ^ 4 + ((-32 : ℝ) / 3) * (h ^ 2 * (q h) ^ 2)⁻¹ * h ^ 4 else 0)

noncomputable def ri (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 11 then (4 : ℝ) * (p h)⁻¹ * (a h) + (-4 : ℝ) * (p h)⁻¹ * h ^ 2 + (4 : ℝ) * (p h)⁻¹ + (2 : ℝ) else 0) +
  (if k = 19 then (-4 : ℝ) * (p h)⁻¹ * h ^ 2 + (4 : ℝ) * (p h)⁻¹ + (2 : ℝ) else 0)

set_option maxHeartbeats 800000 in
theorem resid_0 (h : ℝ) :
    resid h 10 0 = ((rr h 0 : ℝ) : ℂ) + ((ri h 0 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_1 (h : ℝ) :
    resid h 10 1 = ((rr h 1 : ℝ) : ℂ) + ((ri h 1 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_2 (h : ℝ) :
    resid h 10 2 = ((rr h 2 : ℝ) : ℂ) + ((ri h 2 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_3 (h : ℝ) :
    resid h 10 3 = ((rr h 3 : ℝ) : ℂ) + ((ri h 3 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_4 (h : ℝ) :
    resid h 10 4 = ((rr h 4 : ℝ) : ℂ) + ((ri h 4 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_5 (h : ℝ) :
    resid h 10 5 = ((rr h 5 : ℝ) : ℂ) + ((ri h 5 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_6 (h : ℝ) :
    resid h 10 6 = ((rr h 6 : ℝ) : ℂ) + ((ri h 6 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_7 (h : ℝ) :
    resid h 10 7 = ((rr h 7 : ℝ) : ℂ) + ((ri h 7 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_8 (h : ℝ) :
    resid h 10 8 = ((rr h 8 : ℝ) : ℂ) + ((ri h 8 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_9 (h : ℝ) :
    resid h 10 9 = ((rr h 9 : ℝ) : ℂ) + ((ri h 9 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_10 (h : ℝ) :
    resid h 10 10 = ((rr h 10 : ℝ) : ℂ) + ((ri h 10 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp [← Complex.ofReal_pow] <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_11 (h : ℝ) :
    resid h 10 11 = ((rr h 11 : ℝ) : ℂ) + ((ri h 11 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_12 (h : ℝ) :
    resid h 10 12 = ((rr h 12 : ℝ) : ℂ) + ((ri h 12 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_13 (h : ℝ) :
    resid h 10 13 = ((rr h 13 : ℝ) : ℂ) + ((ri h 13 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_14 (h : ℝ) :
    resid h 10 14 = ((rr h 14 : ℝ) : ℂ) + ((ri h 14 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_15 (h : ℝ) :
    resid h 10 15 = ((rr h 15 : ℝ) : ℂ) + ((ri h 15 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_16 (h : ℝ) :
    resid h 10 16 = ((rr h 16 : ℝ) : ℂ) + ((ri h 16 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_17 (h : ℝ) :
    resid h 10 17 = ((rr h 17 : ℝ) : ℂ) + ((ri h 17 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_18 (h : ℝ) :
    resid h 10 18 = ((rr h 18 : ℝ) : ℂ) + ((ri h 18 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_19 (h : ℝ) :
    resid h 10 19 = ((rr h 19 : ℝ) : ℂ) + ((ri h 19 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_20 (h : ℝ) :
    resid h 10 20 = ((rr h 20 : ℝ) : ℂ) + ((ri h 20 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_21 (h : ℝ) :
    resid h 10 21 = ((rr h 21 : ℝ) : ℂ) + ((ri h 21 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_22 (h : ℝ) :
    resid h 10 22 = ((rr h 22 : ℝ) : ℂ) + ((ri h 22 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_23 (h : ℝ) :
    resid h 10 23 = ((rr h 23 : ℝ) : ℂ) + ((ri h 23 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row19, L_row10, L_row11, L_row19] <;> (apply Complex.ext <;> simp <;> ring)

theorem resid_row (h : ℝ) (k : Fin 24) :
    resid h 10 k = ((rr h k : ℝ) : ℂ) + ((ri h k : ℝ) : ℂ) * Complex.I := by
  fin_cases k
  · exact resid_0 h
  · exact resid_1 h
  · exact resid_2 h
  · exact resid_3 h
  · exact resid_4 h
  · exact resid_5 h
  · exact resid_6 h
  · exact resid_7 h
  · exact resid_8 h
  · exact resid_9 h
  · exact resid_10 h
  · exact resid_11 h
  · exact resid_12 h
  · exact resid_13 h
  · exact resid_14 h
  · exact resid_15 h
  · exact resid_16 h
  · exact resid_17 h
  · exact resid_18 h
  · exact resid_19 h
  · exact resid_20 h
  · exact resid_21 h
  · exact resid_22 h
  · exact resid_23 h

theorem realify_LL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 10) (Fin.castAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row]
  simp

theorem realify_LR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 10) (Fin.natAdd 24 k) = -ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row]
  simp

theorem realify_RL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 10) (Fin.castAdd 24 k) = ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row]
  simp

theorem realify_RR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 10) (Fin.natAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row]
  simp

theorem clear_LL_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 5 = B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : rr (2 * z / (1 + z ^ 2)) 5 = ((32 : ℝ) / 3) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) * (2 * z / (1 + z ^ 2)) ^ 3 := by
    simp [rr]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_LL_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 10 = B557.pev [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : rr (2 * z / (1 + z ^ 2)) 10 = (1 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (a (2 * z / (1 + z ^ 2))) ^ 2 + (2 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (a (2 * z / (1 + z ^ 2))) + (-6 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (2 * z / (1 + z ^ 2)) ^ 2 + (6 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ + (2 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 4 + (8 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 2 * (2 * z / (1 + z ^ 2)) ^ 2 + (16 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (2 * z / (1 + z ^ 2)) ^ 4 + (1 : ℝ) * (1 / (4 * (2 * z / (1 + z ^ 2)) ^ 2)) + (4 : ℝ) := by
    simp [rr]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_LL_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 15 = B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : rr (2 * z / (1 + z ^ 2)) 15 = (2 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 4 + (8 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 2 * (2 * z / (1 + z ^ 2)) ^ 2 := by
    simp [rr]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_LL_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 20 = B557.pev [-72, 0, 576, 0, -5856, 0, -1088, 0, 12880, 0, -1088, 0, -5856, 0, 576, 0, -72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : rr (2 * z / (1 + z ^ 2)) 20 = (-2 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (a (2 * z / (1 + z ^ 2))) + (2 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (2 * z / (1 + z ^ 2)) ^ 2 + (-2 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ + (-2 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 4 + ((-32 : ℝ) / 3) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (2 * z / (1 + z ^ 2)) ^ 4 := by
    simp [rr]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      (if k = 5 then B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z else 0) +
      (if k = 10 then B557.pev [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] z else 0) +
      (if k = 15 then B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z else 0) +
      (if k = 20 then B557.pev [-72, 0, 576, 0, -5856, 0, -1088, 0, 12880, 0, -1088, 0, -5856, 0, 576, 0, -72] z else 0) := by
  rcases eq_or_ne k 5 with rfl | h5
  · rw [clear_LL_5 z hz0 hz1]; simp
  rcases eq_or_ne k 10 with rfl | h10
  · rw [clear_LL_10 z hz0 hz1]; simp
  rcases eq_or_ne k 15 with rfl | h15
  · rw [clear_LL_15 z hz0 hz1]; simp
  rcases eq_or_ne k 20 with rfl | h20
  · rw [clear_LL_20 z hz0 hz1]; simp
  simp [rr, h5, h10, h15, h20]

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 10) (Fin.castAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_LL z hz0 hz1, quad_10_castAdd]

theorem clear_LR_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    -(lam z * ri (2 * z / (1 + z ^ 2)) 11) = B557.pev [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : ri (2 * z / (1 + z ^ 2)) 11 = (4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (a (2 * z / (1 + z ^ 2))) + (-4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (2 * z / (1 + z ^ 2)) ^ 2 + (4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ + (2 : ℝ) := by
    simp [ri]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_LR_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    -(lam z * ri (2 * z / (1 + z ^ 2)) 19) = B557.pev [0, 0, -864, 0, -4032, 0, -672, 0, 11136, 0, -672, 0, -4032, 0, -864, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : ri (2 * z / (1 + z ^ 2)) 19 = (-4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (2 * z / (1 + z ^ 2)) ^ 2 + (4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ + (2 : ℝ) := by
    simp [ri]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    -(lam z * ri (2 * z / (1 + z ^ 2)) k) =
      (if k = 11 then B557.pev [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] z else 0) +
      (if k = 19 then B557.pev [0, 0, -864, 0, -4032, 0, -672, 0, 11136, 0, -672, 0, -4032, 0, -864, 0, 0] z else 0) := by
  rcases eq_or_ne k 11 with rfl | h11
  · rw [clear_LR_11 z hz0 hz1]; simp
  rcases eq_or_ne k 19 with rfl | h19
  · rw [clear_LR_19 z hz0 hz1]; simp
  simp [ri, h11, h19]

theorem quad_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 10) (Fin.natAdd 24 k) = -(lam z * ri (2 * z / (1 + z ^ 2)) k) := by
  rw [clear_LR z hz0 hz1, quad_10_natAdd]

theorem clear_RL_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 11 = B557.pev [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : ri (2 * z / (1 + z ^ 2)) 11 = (4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (a (2 * z / (1 + z ^ 2))) + (-4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (2 * z / (1 + z ^ 2)) ^ 2 + (4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ + (2 : ℝ) := by
    simp [ri]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_RL_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 19 = B557.pev [0, 0, 864, 0, 4032, 0, 672, 0, -11136, 0, 672, 0, 4032, 0, 864, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : ri (2 * z / (1 + z ^ 2)) 19 = (-4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (2 * z / (1 + z ^ 2)) ^ 2 + (4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ + (2 : ℝ) := by
    simp [ri]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * ri (2 * z / (1 + z ^ 2)) k =
      (if k = 11 then B557.pev [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] z else 0) +
      (if k = 19 then B557.pev [0, 0, 864, 0, 4032, 0, 672, 0, -11136, 0, 672, 0, 4032, 0, 864, 0, 0] z else 0) := by
  rcases eq_or_ne k 11 with rfl | h11
  · rw [clear_RL_11 z hz0 hz1]; simp
  rcases eq_or_ne k 19 with rfl | h19
  · rw [clear_RL_19 z hz0 hz1]; simp
  simp [ri, h11, h19]

theorem quad_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 10) (Fin.castAdd 24 k) = lam z * ri (2 * z / (1 + z ^ 2)) k := by
  rw [clear_RL z hz0 hz1, quad_34_castAdd]

theorem clear_RR_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 5 = B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : rr (2 * z / (1 + z ^ 2)) 5 = ((32 : ℝ) / 3) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) * (2 * z / (1 + z ^ 2)) ^ 3 := by
    simp [rr]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_RR_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 10 = B557.pev [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : rr (2 * z / (1 + z ^ 2)) 10 = (1 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (a (2 * z / (1 + z ^ 2))) ^ 2 + (2 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (a (2 * z / (1 + z ^ 2))) + (-6 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (2 * z / (1 + z ^ 2)) ^ 2 + (6 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ + (2 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 4 + (8 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 2 * (2 * z / (1 + z ^ 2)) ^ 2 + (16 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (2 * z / (1 + z ^ 2)) ^ 4 + (1 : ℝ) * (1 / (4 * (2 * z / (1 + z ^ 2)) ^ 2)) + (4 : ℝ) := by
    simp [rr]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_RR_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 15 = B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : rr (2 * z / (1 + z ^ 2)) 15 = (2 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 4 + (8 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 2 * (2 * z / (1 + z ^ 2)) ^ 2 := by
    simp [rr]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_RR_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 20 = B557.pev [-72, 0, 576, 0, -5856, 0, -1088, 0, 12880, 0, -1088, 0, -5856, 0, 576, 0, -72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : rr (2 * z / (1 + z ^ 2)) 20 = (-2 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (a (2 * z / (1 + z ^ 2))) + (2 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (2 * z / (1 + z ^ 2)) ^ 2 + (-2 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ + (-2 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 4 + ((-32 : ℝ) / 3) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (2 * z / (1 + z ^ 2)) ^ 4 := by
    simp [rr]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      (if k = 5 then B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z else 0) +
      (if k = 10 then B557.pev [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] z else 0) +
      (if k = 15 then B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z else 0) +
      (if k = 20 then B557.pev [-72, 0, 576, 0, -5856, 0, -1088, 0, 12880, 0, -1088, 0, -5856, 0, 576, 0, -72] z else 0) := by
  rcases eq_or_ne k 5 with rfl | h5
  · rw [clear_RR_5 z hz0 hz1]; simp
  rcases eq_or_ne k 10 with rfl | h10
  · rw [clear_RR_10 z hz0 hz1]; simp
  rcases eq_or_ne k 15 with rfl | h15
  · rw [clear_RR_15 z hz0 hz1]; simp
  rcases eq_or_ne k 20 with rfl | h20
  · rw [clear_RR_20 z hz0 hz1]; simp
  simp [rr, h5, h10, h15, h20]

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 10) (Fin.natAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_RR z hz0 hz1, quad_34_natAdd]

end R10

theorem literal_low074_mode_2_row_10
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 10 ∨ i.val = 34) :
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
  · obtain rfl : i = Fin.castAdd 24 (10 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R10.realify_LL]; exact R10.quad_LL z hz0 hz1 k
    | right k => rw [R10.realify_LR, mul_neg]; exact R10.quad_LR z hz0 hz1 k
  · obtain rfl : i = Fin.natAdd 24 (10 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R10.realify_RL]; exact R10.quad_RL z hz0 hz1 k
    | right k => rw [R10.realify_RR]; exact R10.quad_RR z hz0 hz1 k


namespace R11

theorem gram_row (v : ℝ) (k : Fin 24) :
    ((mode2 v).conjTranspose * mode2 v) 11 k =
      star (mode2 v 10 11) * mode2 v 10 k + star (mode2 v 11 11) * mode2 v 11 k + star (mode2 v 20 11) * mode2 v 20 k := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({10, 11, 20} : Finset (Fin 24)))]
  · simp [Finset.sum_insert, Matrix.conjTranspose_apply, add_assoc]
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [Matrix.conjTranspose_apply, mode2_apply, G_col, L_col, hm]

theorem Mn2sq_row (k : Fin 24) :
    (Mn2 * Mn2) 11 k = Mn2 11 10 * Mn2 10 k + Mn2 11 11 * Mn2 11 k + Mn2 11 20 * Mn2 20 k := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({10, 11, 20} : Finset (Fin 24)))]
  · simp [Finset.sum_insert, add_assoc]
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [Mn2_apply, G_row11, hm, Ne.symm hm.1, Ne.symm hm.2.1, Ne.symm hm.2.2]

noncomputable def rr (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 4 then ((-32 : ℝ) / 3) * (h ^ 2 * (q h) ^ 2)⁻¹ * (s h) * h ^ 3 else 0) +
  (if k = 11 then (1 : ℝ) * (p h)⁻¹ * (a h) ^ 2 + (2 : ℝ) * (p h)⁻¹ * (a h) + (-6 : ℝ) * (p h)⁻¹ * h ^ 2 + (6 : ℝ) * (p h)⁻¹ + (2 : ℝ) * (h ^ 2 * (q h) ^ 2)⁻¹ * (s h) ^ 4 + (8 : ℝ) * (h ^ 2 * (q h) ^ 2)⁻¹ * (s h) ^ 2 * h ^ 2 + (16 : ℝ) * (h ^ 2 * (q h) ^ 2)⁻¹ * h ^ 4 + (1 : ℝ) * (1 / (4 * h ^ 2)) + (4 : ℝ) else 0) +
  (if k = 12 then (-2 : ℝ) * (h ^ 2 * (q h) ^ 2)⁻¹ * (s h) ^ 4 + (-8 : ℝ) * (h ^ 2 * (q h) ^ 2)⁻¹ * (s h) ^ 2 * h ^ 2 else 0) +
  (if k = 19 then (2 : ℝ) * (p h)⁻¹ * (a h) + (-2 : ℝ) * (p h)⁻¹ * h ^ 2 + (2 : ℝ) * (p h)⁻¹ + (2 : ℝ) * (h ^ 2 * (q h) ^ 2)⁻¹ * (s h) ^ 4 + ((32 : ℝ) / 3) * (h ^ 2 * (q h) ^ 2)⁻¹ * h ^ 4 else 0)

noncomputable def ri (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 10 then (-4 : ℝ) * (p h)⁻¹ * (a h) + (4 : ℝ) * (p h)⁻¹ * h ^ 2 + (-4 : ℝ) * (p h)⁻¹ + (-2 : ℝ) else 0) +
  (if k = 20 then (-4 : ℝ) * (p h)⁻¹ * h ^ 2 + (4 : ℝ) * (p h)⁻¹ + (2 : ℝ) else 0)

set_option maxHeartbeats 800000 in
theorem resid_0 (h : ℝ) :
    resid h 11 0 = ((rr h 0 : ℝ) : ℂ) + ((ri h 0 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_1 (h : ℝ) :
    resid h 11 1 = ((rr h 1 : ℝ) : ℂ) + ((ri h 1 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_2 (h : ℝ) :
    resid h 11 2 = ((rr h 2 : ℝ) : ℂ) + ((ri h 2 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_3 (h : ℝ) :
    resid h 11 3 = ((rr h 3 : ℝ) : ℂ) + ((ri h 3 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_4 (h : ℝ) :
    resid h 11 4 = ((rr h 4 : ℝ) : ℂ) + ((ri h 4 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_5 (h : ℝ) :
    resid h 11 5 = ((rr h 5 : ℝ) : ℂ) + ((ri h 5 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_6 (h : ℝ) :
    resid h 11 6 = ((rr h 6 : ℝ) : ℂ) + ((ri h 6 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_7 (h : ℝ) :
    resid h 11 7 = ((rr h 7 : ℝ) : ℂ) + ((ri h 7 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_8 (h : ℝ) :
    resid h 11 8 = ((rr h 8 : ℝ) : ℂ) + ((ri h 8 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_9 (h : ℝ) :
    resid h 11 9 = ((rr h 9 : ℝ) : ℂ) + ((ri h 9 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_10 (h : ℝ) :
    resid h 11 10 = ((rr h 10 : ℝ) : ℂ) + ((ri h 10 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_11 (h : ℝ) :
    resid h 11 11 = ((rr h 11 : ℝ) : ℂ) + ((ri h 11 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp [← Complex.ofReal_pow] <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_12 (h : ℝ) :
    resid h 11 12 = ((rr h 12 : ℝ) : ℂ) + ((ri h 12 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_13 (h : ℝ) :
    resid h 11 13 = ((rr h 13 : ℝ) : ℂ) + ((ri h 13 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_14 (h : ℝ) :
    resid h 11 14 = ((rr h 14 : ℝ) : ℂ) + ((ri h 14 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_15 (h : ℝ) :
    resid h 11 15 = ((rr h 15 : ℝ) : ℂ) + ((ri h 15 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_16 (h : ℝ) :
    resid h 11 16 = ((rr h 16 : ℝ) : ℂ) + ((ri h 16 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_17 (h : ℝ) :
    resid h 11 17 = ((rr h 17 : ℝ) : ℂ) + ((ri h 17 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_18 (h : ℝ) :
    resid h 11 18 = ((rr h 18 : ℝ) : ℂ) + ((ri h 18 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_19 (h : ℝ) :
    resid h 11 19 = ((rr h 19 : ℝ) : ℂ) + ((ri h 19 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_20 (h : ℝ) :
    resid h 11 20 = ((rr h 20 : ℝ) : ℂ) + ((ri h 20 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_21 (h : ℝ) :
    resid h 11 21 = ((rr h 21 : ℝ) : ℂ) + ((ri h 21 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_22 (h : ℝ) :
    resid h 11 22 = ((rr h 22 : ℝ) : ℂ) + ((ri h 22 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

set_option maxHeartbeats 800000 in
theorem resid_23 (h : ℝ) :
    resid h 11 23 = ((rr h 23 : ℝ) : ℂ) + ((ri h 23 : ℝ) : ℂ) * Complex.I := by
  simp [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row, Mn2sq_row, CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, mode2_apply, Mn2_apply, rr, ri, G_row10, G_row11, G_row20, L_row10, L_row11, L_row20] <;> (apply Complex.ext <;> simp <;> ring)

theorem resid_row (h : ℝ) (k : Fin 24) :
    resid h 11 k = ((rr h k : ℝ) : ℂ) + ((ri h k : ℝ) : ℂ) * Complex.I := by
  fin_cases k
  · exact resid_0 h
  · exact resid_1 h
  · exact resid_2 h
  · exact resid_3 h
  · exact resid_4 h
  · exact resid_5 h
  · exact resid_6 h
  · exact resid_7 h
  · exact resid_8 h
  · exact resid_9 h
  · exact resid_10 h
  · exact resid_11 h
  · exact resid_12 h
  · exact resid_13 h
  · exact resid_14 h
  · exact resid_15 h
  · exact resid_16 h
  · exact resid_17 h
  · exact resid_18 h
  · exact resid_19 h
  · exact resid_20 h
  · exact resid_21 h
  · exact resid_22 h
  · exact resid_23 h

theorem realify_LL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 11) (Fin.castAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row]
  simp

theorem realify_LR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 11) (Fin.natAdd 24 k) = -ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row]
  simp

theorem realify_RL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 11) (Fin.castAdd 24 k) = ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row]
  simp

theorem realify_RR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 11) (Fin.natAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row]
  simp

theorem clear_LL_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 4 = B557.pev [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : rr (2 * z / (1 + z ^ 2)) 4 = ((-32 : ℝ) / 3) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) * (2 * z / (1 + z ^ 2)) ^ 3 := by
    simp [rr]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_LL_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 11 = B557.pev [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : rr (2 * z / (1 + z ^ 2)) 11 = (1 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (a (2 * z / (1 + z ^ 2))) ^ 2 + (2 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (a (2 * z / (1 + z ^ 2))) + (-6 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (2 * z / (1 + z ^ 2)) ^ 2 + (6 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ + (2 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 4 + (8 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 2 * (2 * z / (1 + z ^ 2)) ^ 2 + (16 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (2 * z / (1 + z ^ 2)) ^ 4 + (1 : ℝ) * (1 / (4 * (2 * z / (1 + z ^ 2)) ^ 2)) + (4 : ℝ) := by
    simp [rr]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_LL_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 12 = B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : rr (2 * z / (1 + z ^ 2)) 12 = (-2 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 4 + (-8 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 2 * (2 * z / (1 + z ^ 2)) ^ 2 := by
    simp [rr]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_LL_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 19 = B557.pev [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : rr (2 * z / (1 + z ^ 2)) 19 = (2 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (a (2 * z / (1 + z ^ 2))) + (-2 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (2 * z / (1 + z ^ 2)) ^ 2 + (2 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ + (2 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 4 + ((32 : ℝ) / 3) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (2 * z / (1 + z ^ 2)) ^ 4 := by
    simp [rr]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      (if k = 4 then B557.pev [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] z else 0) +
      (if k = 11 then B557.pev [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] z else 0) +
      (if k = 12 then B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z else 0) +
      (if k = 19 then B557.pev [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] z else 0) := by
  rcases eq_or_ne k 4 with rfl | h4
  · rw [clear_LL_4 z hz0 hz1]; simp
  rcases eq_or_ne k 11 with rfl | h11
  · rw [clear_LL_11 z hz0 hz1]; simp
  rcases eq_or_ne k 12 with rfl | h12
  · rw [clear_LL_12 z hz0 hz1]; simp
  rcases eq_or_ne k 19 with rfl | h19
  · rw [clear_LL_19 z hz0 hz1]; simp
  simp [rr, h4, h11, h12, h19]

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 11) (Fin.castAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_LL z hz0 hz1, quad_11_castAdd]

theorem clear_LR_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    -(lam z * ri (2 * z / (1 + z ^ 2)) 10) = B557.pev [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : ri (2 * z / (1 + z ^ 2)) 10 = (-4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (a (2 * z / (1 + z ^ 2))) + (4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (2 * z / (1 + z ^ 2)) ^ 2 + (-4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ + (-2 : ℝ) := by
    simp [ri]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_LR_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    -(lam z * ri (2 * z / (1 + z ^ 2)) 20) = B557.pev [0, 0, -864, 0, -4032, 0, -672, 0, 11136, 0, -672, 0, -4032, 0, -864, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : ri (2 * z / (1 + z ^ 2)) 20 = (-4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (2 * z / (1 + z ^ 2)) ^ 2 + (4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ + (2 : ℝ) := by
    simp [ri]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    -(lam z * ri (2 * z / (1 + z ^ 2)) k) =
      (if k = 10 then B557.pev [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] z else 0) +
      (if k = 20 then B557.pev [0, 0, -864, 0, -4032, 0, -672, 0, 11136, 0, -672, 0, -4032, 0, -864, 0, 0] z else 0) := by
  rcases eq_or_ne k 10 with rfl | h10
  · rw [clear_LR_10 z hz0 hz1]; simp
  rcases eq_or_ne k 20 with rfl | h20
  · rw [clear_LR_20 z hz0 hz1]; simp
  simp [ri, h10, h20]

theorem quad_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 11) (Fin.natAdd 24 k) = -(lam z * ri (2 * z / (1 + z ^ 2)) k) := by
  rw [clear_LR z hz0 hz1, quad_11_natAdd]

theorem clear_RL_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 10 = B557.pev [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : ri (2 * z / (1 + z ^ 2)) 10 = (-4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (a (2 * z / (1 + z ^ 2))) + (4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (2 * z / (1 + z ^ 2)) ^ 2 + (-4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ + (-2 : ℝ) := by
    simp [ri]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_RL_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 20 = B557.pev [0, 0, 864, 0, 4032, 0, 672, 0, -11136, 0, 672, 0, 4032, 0, 864, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : ri (2 * z / (1 + z ^ 2)) 20 = (-4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (2 * z / (1 + z ^ 2)) ^ 2 + (4 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ + (2 : ℝ) := by
    simp [ri]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * ri (2 * z / (1 + z ^ 2)) k =
      (if k = 10 then B557.pev [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] z else 0) +
      (if k = 20 then B557.pev [0, 0, 864, 0, 4032, 0, 672, 0, -11136, 0, 672, 0, 4032, 0, 864, 0, 0] z else 0) := by
  rcases eq_or_ne k 10 with rfl | h10
  · rw [clear_RL_10 z hz0 hz1]; simp
  rcases eq_or_ne k 20 with rfl | h20
  · rw [clear_RL_20 z hz0 hz1]; simp
  simp [ri, h10, h20]

theorem quad_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 11) (Fin.castAdd 24 k) = lam z * ri (2 * z / (1 + z ^ 2)) k := by
  rw [clear_RL z hz0 hz1, quad_35_castAdd]

theorem clear_RR_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 4 = B557.pev [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : rr (2 * z / (1 + z ^ 2)) 4 = ((-32 : ℝ) / 3) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) * (2 * z / (1 + z ^ 2)) ^ 3 := by
    simp [rr]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_RR_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 11 = B557.pev [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : rr (2 * z / (1 + z ^ 2)) 11 = (1 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (a (2 * z / (1 + z ^ 2))) ^ 2 + (2 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (a (2 * z / (1 + z ^ 2))) + (-6 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (2 * z / (1 + z ^ 2)) ^ 2 + (6 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ + (2 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 4 + (8 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 2 * (2 * z / (1 + z ^ 2)) ^ 2 + (16 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (2 * z / (1 + z ^ 2)) ^ 4 + (1 : ℝ) * (1 / (4 * (2 * z / (1 + z ^ 2)) ^ 2)) + (4 : ℝ) := by
    simp [rr]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_RR_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 12 = B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : rr (2 * z / (1 + z ^ 2)) 12 = (-2 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 4 + (-8 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 2 * (2 * z / (1 + z ^ 2)) ^ 2 := by
    simp [rr]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_RR_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 19 = B557.pev [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  have e : rr (2 * z / (1 + z ^ 2)) 19 = (2 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (a (2 * z / (1 + z ^ 2))) + (-2 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ * (2 * z / (1 + z ^ 2)) ^ 2 + (2 : ℝ) * (p (2 * z / (1 + z ^ 2)))⁻¹ + (2 : ℝ) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (s (2 * z / (1 + z ^ 2))) ^ 4 + ((32 : ℝ) / 3) * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ * (2 * z / (1 + z ^ 2)) ^ 4 := by
    simp [rr]
  rw [e]
  try unfold a
  simp only [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      (if k = 4 then B557.pev [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] z else 0) +
      (if k = 11 then B557.pev [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] z else 0) +
      (if k = 12 then B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z else 0) +
      (if k = 19 then B557.pev [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] z else 0) := by
  rcases eq_or_ne k 4 with rfl | h4
  · rw [clear_RR_4 z hz0 hz1]; simp
  rcases eq_or_ne k 11 with rfl | h11
  · rw [clear_RR_11 z hz0 hz1]; simp
  rcases eq_or_ne k 12 with rfl | h12
  · rw [clear_RR_12 z hz0 hz1]; simp
  rcases eq_or_ne k 19 with rfl | h19
  · rw [clear_RR_19 z hz0 hz1]; simp
  simp [rr, h4, h11, h12, h19]

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 11) (Fin.natAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_RR z hz0 hz1, quad_35_natAdd]

end R11

theorem literal_low074_mode_2_row_11
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 11 ∨ i.val = 35) :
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
  · obtain rfl : i = Fin.castAdd 24 (11 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R11.realify_LL]; exact R11.quad_LL z hz0 hz1 k
    | right k => rw [R11.realify_LR, mul_neg]; exact R11.quad_LR z hz0 hz1 k
  · obtain rfl : i = Fin.natAdd 24 (11 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R11.realify_RL]; exact R11.quad_RL z hz0 hz1 k
    | right k => rw [R11.realify_RR]; exact R11.quad_RR z hz0 hz1 k


end CPhysLow074Mode2Rows10_11Clearing240
