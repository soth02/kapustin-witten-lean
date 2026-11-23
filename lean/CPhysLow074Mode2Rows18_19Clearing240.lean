import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007 CPhysOutputHermitianSymmetries134
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows18_19Clearing240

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

noncomputable def Fn (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (Complex.I * (2 : ℂ)) • 1 + lift (G + a h • L)
noncomputable def Mn : Matrix (Fin 24) (Fin 24) ℂ := (2 : ℂ) • 1 - Complex.I • lift G
noncomputable def E (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) • ((Fn h).conjTranspose * Fn h) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 + (2 : ℂ) • Mn -
  ((h ^ 2 / p h : ℝ) : ℂ) • (Mn * Mn)
noncomputable def Ar (h : ℝ) : Mat24 :=
  (p h)⁻¹ • ((4 : ℝ) • 1 - (G + a h • L) * (G + a h • L)) +
  (h ^ 2 * (q h) ^ 2)⁻¹ • ZPN209.litN h (s h) +
  (1 / (4 * h ^ 2) : ℝ) • 1 + (4 : ℝ) • 1 -
  (h ^ 2 / p h) • ((4 : ℝ) • 1 - G * G)
noncomputable def Ai (h : ℝ) : Mat24 :=
  (-4 / p h) • (G + a h • L) - (2 : ℝ) • G + (4 * h ^ 2 / p h) • G
theorem lift_one : lift (1 : Mat24) = 1 := by
  ext i j
  simp [lift, Matrix.one_apply]
theorem gram_of_skew (C : Mat24) (hC : C.transpose = -C) :
    ((Complex.I * (2 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) + lift C).conjTranspose *
      ((Complex.I * (2 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) + lift C) =
      lift ((4 : ℝ) • 1 - C * C) - (Complex.I * 4) • lift C := by
  have hs : (lift C).conjTranspose = -lift C := by rw [lift_conjTranspose, hC, lift_neg]
  have hi : star (Complex.I * (2 : ℂ)) = -(Complex.I * 2) := by simp
  have hi4 : (Complex.I * (2 : ℂ)) * (-(Complex.I * 2)) = 4 := by
    calc _ = -(Complex.I ^ 2) * 4 := by ring
         _ = 4 := by rw [Complex.I_sq]; norm_num
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hs, hi, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    neg_mul, mul_neg, smul_add, smul_neg, smul_smul, lift_sub, lift_smul, lift_mul, lift_one, hi4]
  norm_num only [Complex.ofReal_ofNat]
  module
theorem gram (h : ℝ) : (Fn h).conjTranspose * Fn h =
    lift ((4 : ℝ) • 1 - (G + a h • L) * (G + a h • L)) -
      (Complex.I * 4) • lift (G + a h • L) := by
  apply gram_of_skew
  rw [Matrix.transpose_add, Matrix.transpose_smul, G_skew, L_skew]
  simp only [smul_neg, neg_add]
theorem mn_square : Mn * Mn =
    lift ((4 : ℝ) • 1 - G * G) - (Complex.I * 4) • lift G := by
  simp only [Mn, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
    lift_sub, lift_smul, lift_mul, lift_one, Complex.I_mul_I]
  simp only [smul_sub, smul_add, smul_smul, Complex.I_mul_I]
  norm_num only [Complex.ofReal_ofNat]
  module
theorem E_split (h : ℝ) : E h = lift (Ar h) + Complex.I • lift (Ai h) := by
  unfold E
  rw [gram, mn_square]
  unfold Mn Ar Ai
  simp only [lift_add, lift_sub, lift_smul,
    lift_one, smul_sub, smul_add, smul_smul]
  push_cast
  simp only [div_eq_mul_inv]
  module
theorem E_re (h : ℝ) (r c : Fin 24) : (E h r c).re = Ar h r c := by
  rw [E_split]
  simp [lift, Matrix.add_apply, Matrix.smul_apply, Complex.mul_re]
theorem E_im (h : ℝ) (r c : Fin 24) : (E h r c).im = Ai h r c := by
  rw [E_split]
  simp [lift, Matrix.add_apply, Matrix.smul_apply, Complex.mul_im]
theorem ff (h : ℝ) : (G + a h • L) * (G + a h • L) =
    G * G + (2 * a h) • (G * L) + (a h ^ 2) • (L * L) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, G_L_commute]
  module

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

theorem realify_LL (h : ℝ) (r c : Fin 24) :
    realify (E h) (Fin.castAdd 24 r) (Fin.castAdd 24 c) = Ar h r c := by
  simp only [realify, Fin.addCases_left]; exact E_re h r c
theorem realify_LR (h : ℝ) (r c : Fin 24) :
    realify (E h) (Fin.castAdd 24 r) (Fin.natAdd 24 c) = -Ai h r c := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]; rw [E_im]
theorem realify_RL (h : ℝ) (r c : Fin 24) :
    realify (E h) (Fin.natAdd 24 r) (Fin.castAdd 24 c) = Ai h r c := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]; exact E_im h r c
theorem realify_RR (h : ℝ) (r c : Fin 24) :
    realify (E h) (Fin.natAdd 24 r) (Fin.natAdd 24 c) = Ar h r c := by
  simp only [realify, Fin.addCases_right]; exact E_re h r c


/-! Port fix (job mw43-s74n2rb1819c240-635-3c8949): fixed rows 3 and 6 of the literal
8x8 sign matrix `j`, proved by `simp [..., Matrix.mul_apply, Fin.sum_univ_eight]` (the
pattern of the accepted sibling S74N2RB02_03 `R03.j_row1`), and the slot reductions. -/
theorem j_row3 (m : Fin 8) : KWCPhys363.j 3 m = (if m = 6 then (-1 : ℝ) else 0) := by
  fin_cases m <;>
    simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;>
    norm_num

theorem j_row6 (m : Fin 8) : KWCPhys363.j 6 m = (if m = 3 then (1 : ℝ) else 0) := by
  fin_cases m <;>
    simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;>
    norm_num

theorem slot9 : slot 9 = 3 := Fin.ext rfl
theorem slot10 : slot 10 = 3 := Fin.ext rfl
theorem slot18 : slot 18 = 6 := Fin.ext rfl
theorem slot19 : slot 19 = 6 := Fin.ext rfl
theorem slot20 : slot 20 = 6 := Fin.ext rfl

namespace R18


theorem one_row (k : Fin 24) : (1 : Mat24) 18 k = if k = 18 then 1 else 0 := by
  rw [Matrix.one_apply]; by_cases e : k = 18 <;> simp [e, eq_comm]

theorem j_row_9 (l : Fin 8) : KWCPhys363.j (slot 9) l = (if l = 6 then (-1 : ℝ) else 0) := by
  rw [slot9]; exact j_row3 l

theorem j_row_18 (l : Fin 8) : KWCPhys363.j (slot 18) l = (if l = 3 then (1 : ℝ) else 0) := by
  rw [slot18]; exact j_row6 l

theorem base_G_9 (k : Fin 24) : KWCPhys363.G 9 k = (if k = 18 then (-1 : ℝ) else 0) := by
  have h0 : KWCPhys363.j (slot 9) (slot k) = (if slot k = 6 then (-1 : ℝ) else 0) := j_row_9 _
  simp only [KWCPhys363.G, Matrix.add_apply, kr]
  rw [h0]
  fin_cases k <;> norm_num [slot, fibre, KWCPhys363.L, kr, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_G_18 (k : Fin 24) : KWCPhys363.G 18 k = (if k = 9 then (1 : ℝ) else 0) := by
  have h0 : KWCPhys363.j (slot 18) (slot k) = (if slot k = 3 then (1 : ℝ) else 0) := j_row_18 _
  simp only [KWCPhys363.G, Matrix.add_apply, kr]
  rw [h0]
  fin_cases k <;> norm_num [slot, fibre, KWCPhys363.L, kr, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_0 (k : Fin 24) : KWCPhys363.L 0 k = 0 := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_7 (k : Fin 24) : KWCPhys363.L 7 k = (if k = 8 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_9 (k : Fin 24) : KWCPhys363.L 9 k = 0 := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_18 (k : Fin 24) : KWCPhys363.L 18 k = 0 := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_23 (k : Fin 24) : KWCPhys363.L 23 k = (if k = 22 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_13 (k : Fin 24) : T 13 k = (if k = 17 then (1 : ℝ) else 0) + (if k = 18 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_17 (k : Fin 24) : T 17 k = (if k = 13 then (1 : ℝ) else 0) + (if k = 18 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_18 (k : Fin 24) : T 18 k = (if k = 13 then (1 : ℝ) else 0) + (if k = 17 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_3 (k : Fin 24) : Tt 3 k = 0 := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_13 (k : Fin 24) : Tt 13 k = (if k = 17 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_17 (k : Fin 24) : Tt 17 k = (if k = 13 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_18 (k : Fin 24) : Tt 18 k = 0 := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_0 (k : Fin 24) : Tx 0 k = (if k = 7 then (1 : ℝ) else 0) + (if k = 23 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_3 (k : Fin 24) : Tx 3 k = (if k = 8 then (1 : ℝ) else 0) + (if k = 22 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_18 (k : Fin 24) : Tx 18 k = (if k = 13 then (1 : ℝ) else 0) + (if k = 17 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_18 (k : Fin 24) : KWCPhys363.X 18 k = (if k = 3 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_3 (k : Fin 24) : KWCPhys363.Y 3 k = (if k = 9 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_18 (k : Fin 24) : KWCPhys363.Y 18 k = (if k = 0 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 18 k =
    (if k = 13 then (2 : ℝ) else 0) + (if k = 17 then (2 : ℝ) else 0) + (if k = 18 then (2 : ℝ) else 0) := by
  simp [C4, Matrix.mul_apply, base_G_9, base_G_18, base_L_0, base_L_7, base_L_9, base_L_18, base_L_23, base_T_13, base_T_17, base_T_18, base_Tt_3, base_Tt_13, base_Tt_17, base_Tt_18, base_Tx_0, base_Tx_3, base_Tx_18, base_X_18, base_Y_3, base_Y_18,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c2_row (k : Fin 24) : C2 18 k =
    (if k = 13 then (8 : ℝ) else 0) + (if k = 17 then (8 : ℝ) else 0) := by
  simp [C2, Matrix.mul_apply, base_G_9, base_G_18, base_L_0, base_L_7, base_L_9, base_L_18, base_L_23, base_T_13, base_T_17, base_T_18, base_Tt_3, base_Tt_13, base_Tt_17, base_Tt_18, base_Tx_0, base_Tx_3, base_Tx_18, base_X_18, base_Y_3, base_Y_18,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c1_row (k : Fin 24) : C1 18 k =
    0 := by
  simp [C1, Matrix.mul_apply, base_G_9, base_G_18, base_L_0, base_L_7, base_L_9, base_L_18, base_L_23, base_T_13, base_T_17, base_T_18, base_Tt_3, base_Tt_13, base_Tt_17, base_Tt_18, base_Tx_0, base_Tx_3, base_Tx_18, base_X_18, base_Y_3, base_Y_18,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c0_row (k : Fin 24) : C0 18 k =
    0 := by
  simp [C0, Matrix.mul_apply, base_G_9, base_G_18, base_L_0, base_L_7, base_L_9, base_L_18, base_L_23, base_T_13, base_T_17, base_T_18, base_Tt_3, base_Tt_13, base_Tt_17, base_Tt_18, base_Tx_0, base_Tx_3, base_Tx_18, base_X_18, base_Y_3, base_Y_18,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem gg_row (k : Fin 24) : (KWCPhys363.G * KWCPhys363.G) 18 k =
    (if k = 18 then (-1 : ℝ) else 0) := by
  simp [Matrix.mul_apply, base_G_9, base_G_18, base_L_0, base_L_7, base_L_9, base_L_18, base_L_23, base_T_13, base_T_17, base_T_18, base_Tt_3, base_Tt_13, base_Tt_17, base_Tt_18, base_Tx_0, base_Tx_3, base_Tx_18, base_X_18, base_Y_3, base_Y_18,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem gl_row (k : Fin 24) : (KWCPhys363.G * KWCPhys363.L) 18 k =
    0 := by
  simp [Matrix.mul_apply, base_G_9, base_G_18, base_L_0, base_L_7, base_L_9, base_L_18, base_L_23, base_T_13, base_T_17, base_T_18, base_Tt_3, base_Tt_13, base_Tt_17, base_Tt_18, base_Tx_0, base_Tx_3, base_Tx_18, base_X_18, base_Y_3, base_Y_18,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem ll_row (k : Fin 24) : (KWCPhys363.L * KWCPhys363.L) 18 k =
    0 := by
  simp [Matrix.mul_apply, base_G_9, base_G_18, base_L_0, base_L_7, base_L_9, base_L_18, base_L_23, base_T_13, base_T_17, base_T_18, base_Tt_3, base_Tt_13, base_Tt_17, base_Tt_18, base_Tx_0, base_Tx_3, base_Tx_18, base_X_18, base_Y_3, base_Y_18,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

noncomputable def vA13 (h : ℝ) : ℝ :=
  (p h)⁻¹ * (4 * 0 - ((0 : ℝ) + 2 * a h * (0 : ℝ) + a h ^ 2 * (0 : ℝ))) + (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * (2 : ℝ) + (s h) ^ 2 * h ^ 2 * (8 : ℝ) + s h * h ^ 3 * (0 : ℝ) + h ^ 4 * (0 : ℝ)) + 1 / (4 * h ^ 2) * 0 + 4 * 0 - h ^ 2 / p h * (4 * 0 - (0 : ℝ))

noncomputable def vA17 (h : ℝ) : ℝ :=
  (p h)⁻¹ * (4 * 0 - ((0 : ℝ) + 2 * a h * (0 : ℝ) + a h ^ 2 * (0 : ℝ))) + (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * (2 : ℝ) + (s h) ^ 2 * h ^ 2 * (8 : ℝ) + s h * h ^ 3 * (0 : ℝ) + h ^ 4 * (0 : ℝ)) + 1 / (4 * h ^ 2) * 0 + 4 * 0 - h ^ 2 / p h * (4 * 0 - (0 : ℝ))

noncomputable def vA18 (h : ℝ) : ℝ :=
  (p h)⁻¹ * (4 * 1 - ((-1 : ℝ) + 2 * a h * (0 : ℝ) + a h ^ 2 * (0 : ℝ))) + (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * (2 : ℝ) + (s h) ^ 2 * h ^ 2 * (0 : ℝ) + s h * h ^ 3 * (0 : ℝ) + h ^ 4 * (0 : ℝ)) + 1 / (4 * h ^ 2) * 1 + 4 * 1 - h ^ 2 / p h * (4 * 1 - (-1 : ℝ))

noncomputable def vI9 (h : ℝ) : ℝ :=
  (-4 / p h) * ((1 : ℝ) + a h * (0 : ℝ)) - 2 * (1 : ℝ) + (4 * h ^ 2 / p h) * (1 : ℝ)

theorem Ar_row (h : ℝ) (k : Fin 24) : Ar h 18 k =
      (if k = 13 then vA13 h else 0) +
      (if k = 17 then vA17 h else 0) +
      (if k = 18 then vA18 h else 0) := by
  simp only [Ar, ff, normal_form, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    one_row, gg_row, gl_row, ll_row, c4_row, c2_row, c1_row, c0_row, vA13, vA17, vA18]
  split_ifs <;> ring

theorem Ai_row (h : ℝ) (k : Fin 24) : Ai h 18 k =
      (if k = 9 then vI9 h else 0) := by
  simp only [Ai, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    base_G_18, base_L_18, vI9]
  split_ifs <;> ring

theorem clearA_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * vA13 (2 * z / (1 + z ^ 2)) = B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  unfold vA13
  unfold a
  rw [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clearA_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * vA17 (2 * z / (1 + z ^ 2)) = B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  unfold vA17
  unfold a
  rw [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clearA_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * vA18 (2 * z / (1 + z ^ 2)) = B557.pev [81, 0, 1068, 0, 6436, 0, 1236, 0, -17642, 0, 1236, 0, 6436, 0, 1068, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  unfold vA18
  unfold a
  rw [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clearI_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * vI9 (2 * z / (1 + z ^ 2)) = B557.pev [0, 0, -864, 0, -4032, 0, -672, 0, 11136, 0, -672, 0, -4032, 0, -864, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  unfold vI9
  unfold a
  rw [chart_p, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_rowA (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * Ar (2 * z / (1 + z ^ 2)) 18 k =
      (if k = 13 then B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z else 0) +
      (if k = 17 then B557.pev [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] z else 0) +
      (if k = 18 then B557.pev [81, 0, 1068, 0, 6436, 0, 1236, 0, -17642, 0, 1236, 0, 6436, 0, 1068, 0, 81] z else 0) := by
  rw [Ar_row]
  simp only [mul_add, mul_ite, mul_zero, clearA_13 z hz0 hz1, clearA_17 z hz0 hz1, clearA_18 z hz0 hz1]

theorem clear_rowI (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * Ai (2 * z / (1 + z ^ 2)) 18 k =
      (if k = 9 then B557.pev [0, 0, -864, 0, -4032, 0, -672, 0, 11136, 0, -672, 0, -4032, 0, -864, 0, 0] z else 0) := by
  rw [Ai_row]
  simp only [mul_add, mul_ite, mul_zero, clearI_9 z hz0 hz1]

theorem qg18_0 : B557.pget B074.Q_n2g3 3 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg18_1 : B557.pget B074.Q_n2g3 3 1 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by
  decide +kernel

theorem qg18_2 : B557.pget B074.Q_n2g3 3 2 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by
  decide +kernel

theorem qg18_3 : B557.pget B074.Q_n2g3 3 3 = [81, 0, 1068, 0, 6436, 0, 1236, 0, -17642, 0, 1236, 0, 6436, 0, 1068, 0, 81] := by
  decide +kernel

theorem qg18_4 : B557.pget B074.Q_n2g3 3 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg18_5 : B557.pget B074.Q_n2g3 3 5 = [0, 0, 864, 0, 4032, 0, 672, 0, -11136, 0, 672, 0, 4032, 0, 864, 0, 0] := by
  decide +kernel

theorem qg18_6 : B557.pget B074.Q_n2g3 3 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg18_7 : B557.pget B074.Q_n2g3 3 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg42_0 : B557.pget B074.Q_n2g0 7 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg42_1 : B557.pget B074.Q_n2g0 7 1 = [0, 0, -864, 0, -4032, 0, -672, 0, 11136, 0, -672, 0, -4032, 0, -864, 0, 0] := by
  decide +kernel

theorem qg42_2 : B557.pget B074.Q_n2g0 7 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg42_3 : B557.pget B074.Q_n2g0 7 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg42_4 : B557.pget B074.Q_n2g0 7 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg42_5 : B557.pget B074.Q_n2g0 7 5 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by
  decide +kernel

theorem qg42_6 : B557.pget B074.Q_n2g0 7 6 = [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] := by
  decide +kernel

theorem qg42_7 : B557.pget B074.Q_n2g0 7 7 = [81, 0, 1068, 0, 6436, 0, 1236, 0, -17642, 0, 1236, 0, 6436, 0, 1068, 0, 81] := by
  decide +kernel

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 18) (Fin.castAdd 24 k) = lam z * Ar (2 * z / (1 + z ^ 2)) 18 k := by
  rw [clear_rowA z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg18_0, qg18_1, qg18_2, qg18_3, qg18_4, qg18_5, qg18_6, qg18_7] <;> ring

theorem quad_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 18) (Fin.natAdd 24 k) = -(lam z * Ai (2 * z / (1 + z ^ 2)) 18 k) := by
  rw [clear_rowI z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg18_0, qg18_1, qg18_2, qg18_3, qg18_4, qg18_5, qg18_6, qg18_7] <;> ring

theorem quad_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 18) (Fin.castAdd 24 k) = lam z * Ai (2 * z / (1 + z ^ 2)) 18 k := by
  rw [clear_rowI z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg42_0, qg42_1, qg42_2, qg42_3, qg42_4, qg42_5, qg42_6, qg42_7] <;> ring

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 18) (Fin.natAdd 24 k) = lam z * Ar (2 * z / (1 + z ^ 2)) 18 k := by
  rw [clear_rowA z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg42_0, qg42_1, qg42_2, qg42_3, qg42_4, qg42_5, qg42_6, qg42_7] <;> ring

end R18


theorem literal_low074_mode_2_row_18
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 18 ∨ i.val = 42) :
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
  intro idx tab Q h Fn' Mn' E' Er
  show qmat z i j = lam z * realify (E (2 * z / (1 + z ^ 2))) i j
  rcases hi with hi | hi
  · obtain rfl : i = Fin.castAdd 24 (18 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [realify_LL]; exact R18.quad_LL z hz0 hz1 k
    | right k => rw [realify_LR, mul_neg]; exact R18.quad_LR z hz0 hz1 k
  · obtain rfl : i = Fin.natAdd 24 (18 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [realify_RL]; exact R18.quad_RL z hz0 hz1 k
    | right k => rw [realify_RR]; exact R18.quad_RR z hz0 hz1 k


namespace R19


theorem one_row (k : Fin 24) : (1 : Mat24) 19 k = if k = 19 then 1 else 0 := by
  rw [Matrix.one_apply]; by_cases e : k = 19 <;> simp [e, eq_comm]

theorem j_row_10 (l : Fin 8) : KWCPhys363.j (slot 10) l = (if l = 6 then (-1 : ℝ) else 0) := by
  rw [slot10]; exact j_row3 l

theorem j_row_19 (l : Fin 8) : KWCPhys363.j (slot 19) l = (if l = 3 then (1 : ℝ) else 0) := by
  rw [slot19]; exact j_row6 l

theorem j_row_20 (l : Fin 8) : KWCPhys363.j (slot 20) l = (if l = 3 then (1 : ℝ) else 0) := by
  rw [slot20]; exact j_row6 l

theorem base_G_10 (k : Fin 24) : KWCPhys363.G 10 k = (if k = 11 then (-1 : ℝ) else 0) + (if k = 19 then (-1 : ℝ) else 0) := by
  have h0 : KWCPhys363.j (slot 10) (slot k) = (if slot k = 6 then (-1 : ℝ) else 0) := j_row_10 _
  simp only [KWCPhys363.G, Matrix.add_apply, kr]
  rw [h0]
  fin_cases k <;> norm_num [slot, fibre, KWCPhys363.L, kr, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_G_19 (k : Fin 24) : KWCPhys363.G 19 k = (if k = 10 then (1 : ℝ) else 0) + (if k = 20 then (-1 : ℝ) else 0) := by
  have h0 : KWCPhys363.j (slot 19) (slot k) = (if slot k = 3 then (1 : ℝ) else 0) := j_row_19 _
  simp only [KWCPhys363.G, Matrix.add_apply, kr]
  rw [h0]
  fin_cases k <;> norm_num [slot, fibre, KWCPhys363.L, kr, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_G_20 (k : Fin 24) : KWCPhys363.G 20 k = (if k = 11 then (1 : ℝ) else 0) + (if k = 19 then (1 : ℝ) else 0) := by
  have h0 : KWCPhys363.j (slot 20) (slot k) = (if slot k = 3 then (1 : ℝ) else 0) := j_row_20 _
  simp only [KWCPhys363.G, Matrix.add_apply, kr]
  rw [h0]
  fin_cases k <;> norm_num [slot, fibre, KWCPhys363.L, kr, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_1 (k : Fin 24) : KWCPhys363.L 1 k = (if k = 2 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_6 (k : Fin 24) : KWCPhys363.L 6 k = 0 := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_10 (k : Fin 24) : KWCPhys363.L 10 k = (if k = 11 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_19 (k : Fin 24) : KWCPhys363.L 19 k = (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_20 (k : Fin 24) : KWCPhys363.L 20 k = (if k = 19 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_11 (k : Fin 24) : T 11 k = (if k = 12 then (-1 : ℝ) else 0) + (if k = 19 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_12 (k : Fin 24) : T 12 k = (if k = 11 then (-1 : ℝ) else 0) + (if k = 19 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_19 (k : Fin 24) : T 19 k = (if k = 11 then (1 : ℝ) else 0) + (if k = 12 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_4 (k : Fin 24) : Tt 4 k = (if k = 2 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_11 (k : Fin 24) : Tt 11 k = (if k = 19 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_12 (k : Fin 24) : Tt 12 k = 0 := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_19 (k : Fin 24) : Tt 19 k = (if k = 11 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_1 (k : Fin 24) : Tx 1 k = (if k = 6 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_2 (k : Fin 24) : Tx 2 k = (if k = 21 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_4 (k : Fin 24) : Tx 4 k = (if k = 21 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_19 (k : Fin 24) : Tx 19 k = (if k = 12 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_19 (k : Fin 24) : KWCPhys363.X 19 k = (if k = 4 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_4 (k : Fin 24) : KWCPhys363.Y 4 k = (if k = 10 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_19 (k : Fin 24) : KWCPhys363.Y 19 k = (if k = 1 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [KWCPhys363.G, KWCPhys363.j, T, Tx, Tt, KWCPhys363.X, KWCPhys363.Y, KWCPhys363.L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 19 k =
    (if k = 11 then (2 : ℝ) else 0) + (if k = 12 then (-2 : ℝ) else 0) + (if k = 19 then (2 : ℝ) else 0) := by
  simp [C4, Matrix.mul_apply, base_G_10, base_G_19, base_G_20, base_L_1, base_L_6, base_L_10, base_L_19, base_L_20, base_T_11, base_T_12, base_T_19, base_Tt_4, base_Tt_11, base_Tt_12, base_Tt_19, base_Tx_1, base_Tx_2, base_Tx_4, base_Tx_19, base_X_19, base_Y_4, base_Y_19,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c2_row (k : Fin 24) : C2 19 k =
    (if k = 12 then (-8 : ℝ) else 0) + (if k = 19 then (8 : ℝ) else 0) := by
  simp [C2, Matrix.mul_apply, base_G_10, base_G_19, base_G_20, base_L_1, base_L_6, base_L_10, base_L_19, base_L_20, base_T_11, base_T_12, base_T_19, base_Tt_4, base_Tt_11, base_Tt_12, base_Tt_19, base_Tx_1, base_Tx_2, base_Tx_4, base_Tx_19, base_X_19, base_Y_4, base_Y_19,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c1_row (k : Fin 24) : C1 19 k =
    (if k = 2 then (32 / 3 : ℝ) else 0) := by
  simp [C1, Matrix.mul_apply, base_G_10, base_G_19, base_G_20, base_L_1, base_L_6, base_L_10, base_L_19, base_L_20, base_T_11, base_T_12, base_T_19, base_Tt_4, base_Tt_11, base_Tt_12, base_Tt_19, base_Tx_1, base_Tx_2, base_Tx_4, base_Tx_19, base_X_19, base_Y_4, base_Y_19,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c0_row (k : Fin 24) : C0 19 k =
    (if k = 11 then (32 / 3 : ℝ) else 0) + (if k = 19 then (16 : ℝ) else 0) := by
  simp [C0, Matrix.mul_apply, base_G_10, base_G_19, base_G_20, base_L_1, base_L_6, base_L_10, base_L_19, base_L_20, base_T_11, base_T_12, base_T_19, base_Tt_4, base_Tt_11, base_Tt_12, base_Tt_19, base_Tx_1, base_Tx_2, base_Tx_4, base_Tx_19, base_X_19, base_Y_4, base_Y_19,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem gg_row (k : Fin 24) : (KWCPhys363.G * KWCPhys363.G) 19 k =
    (if k = 11 then (-2 : ℝ) else 0) + (if k = 19 then (-2 : ℝ) else 0) := by
  simp [Matrix.mul_apply, base_G_10, base_G_19, base_G_20, base_L_1, base_L_6, base_L_10, base_L_19, base_L_20, base_T_11, base_T_12, base_T_19, base_Tt_4, base_Tt_11, base_Tt_12, base_Tt_19, base_Tx_1, base_Tx_2, base_Tx_4, base_Tx_19, base_X_19, base_Y_4, base_Y_19,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem gl_row (k : Fin 24) : (KWCPhys363.G * KWCPhys363.L) 19 k =
    (if k = 11 then (-1 : ℝ) else 0) + (if k = 19 then (-1 : ℝ) else 0) := by
  simp [Matrix.mul_apply, base_G_10, base_G_19, base_G_20, base_L_1, base_L_6, base_L_10, base_L_19, base_L_20, base_T_11, base_T_12, base_T_19, base_Tt_4, base_Tt_11, base_Tt_12, base_Tt_19, base_Tx_1, base_Tx_2, base_Tx_4, base_Tx_19, base_X_19, base_Y_4, base_Y_19,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem ll_row (k : Fin 24) : (KWCPhys363.L * KWCPhys363.L) 19 k =
    (if k = 19 then (-1 : ℝ) else 0) := by
  simp [Matrix.mul_apply, base_G_10, base_G_19, base_G_20, base_L_1, base_L_6, base_L_10, base_L_19, base_L_20, base_T_11, base_T_12, base_T_19, base_Tt_4, base_Tt_11, base_Tt_12, base_Tt_19, base_Tx_1, base_Tx_2, base_Tx_4, base_Tx_19, base_X_19, base_Y_4, base_Y_19,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

noncomputable def vA2 (h : ℝ) : ℝ :=
  (p h)⁻¹ * (4 * 0 - ((0 : ℝ) + 2 * a h * (0 : ℝ) + a h ^ 2 * (0 : ℝ))) + (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * (0 : ℝ) + (s h) ^ 2 * h ^ 2 * (0 : ℝ) + s h * h ^ 3 * (32 / 3 : ℝ) + h ^ 4 * (0 : ℝ)) + 1 / (4 * h ^ 2) * 0 + 4 * 0 - h ^ 2 / p h * (4 * 0 - (0 : ℝ))

noncomputable def vA11 (h : ℝ) : ℝ :=
  (p h)⁻¹ * (4 * 0 - ((-2 : ℝ) + 2 * a h * (-1 : ℝ) + a h ^ 2 * (0 : ℝ))) + (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * (2 : ℝ) + (s h) ^ 2 * h ^ 2 * (0 : ℝ) + s h * h ^ 3 * (0 : ℝ) + h ^ 4 * (32 / 3 : ℝ)) + 1 / (4 * h ^ 2) * 0 + 4 * 0 - h ^ 2 / p h * (4 * 0 - (-2 : ℝ))

noncomputable def vA12 (h : ℝ) : ℝ :=
  (p h)⁻¹ * (4 * 0 - ((0 : ℝ) + 2 * a h * (0 : ℝ) + a h ^ 2 * (0 : ℝ))) + (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * (-2 : ℝ) + (s h) ^ 2 * h ^ 2 * (-8 : ℝ) + s h * h ^ 3 * (0 : ℝ) + h ^ 4 * (0 : ℝ)) + 1 / (4 * h ^ 2) * 0 + 4 * 0 - h ^ 2 / p h * (4 * 0 - (0 : ℝ))

noncomputable def vA19 (h : ℝ) : ℝ :=
  (p h)⁻¹ * (4 * 1 - ((-2 : ℝ) + 2 * a h * (-1 : ℝ) + a h ^ 2 * (-1 : ℝ))) + (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * (2 : ℝ) + (s h) ^ 2 * h ^ 2 * (8 : ℝ) + s h * h ^ 3 * (0 : ℝ) + h ^ 4 * (16 : ℝ)) + 1 / (4 * h ^ 2) * 1 + 4 * 1 - h ^ 2 / p h * (4 * 1 - (-2 : ℝ))

noncomputable def vI10 (h : ℝ) : ℝ :=
  (-4 / p h) * ((1 : ℝ) + a h * (0 : ℝ)) - 2 * (1 : ℝ) + (4 * h ^ 2 / p h) * (1 : ℝ)

noncomputable def vI20 (h : ℝ) : ℝ :=
  (-4 / p h) * ((-1 : ℝ) + a h * (-1 : ℝ)) - 2 * (-1 : ℝ) + (4 * h ^ 2 / p h) * (-1 : ℝ)

theorem Ar_row (h : ℝ) (k : Fin 24) : Ar h 19 k =
      (if k = 2 then vA2 h else 0) +
      (if k = 11 then vA11 h else 0) +
      (if k = 12 then vA12 h else 0) +
      (if k = 19 then vA19 h else 0) := by
  simp only [Ar, ff, normal_form, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    one_row, gg_row, gl_row, ll_row, c4_row, c2_row, c1_row, c0_row, vA2, vA11, vA12, vA19]
  split_ifs <;> ring

theorem Ai_row (h : ℝ) (k : Fin 24) : Ai h 19 k =
      (if k = 10 then vI10 h else 0) +
      (if k = 20 then vI20 h else 0) := by
  simp only [Ai, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    base_G_19, base_L_19, vI10, vI20]
  split_ifs <;> ring

theorem clearA_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * vA2 (2 * z / (1 + z ^ 2)) = B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  unfold vA2
  unfold a
  rw [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clearA_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * vA11 (2 * z / (1 + z ^ 2)) = B557.pev [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  unfold vA11
  unfold a
  rw [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clearA_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * vA12 (2 * z / (1 + z ^ 2)) = B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  unfold vA12
  unfold a
  rw [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clearA_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * vA19 (2 * z / (1 + z ^ 2)) = B557.pev [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  unfold vA19
  unfold a
  rw [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clearI_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * vI10 (2 * z / (1 + z ^ 2)) = B557.pev [0, 0, -864, 0, -4032, 0, -672, 0, 11136, 0, -672, 0, -4032, 0, -864, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  unfold vI10
  unfold a
  rw [chart_p, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clearI_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * vI20 (2 * z / (1 + z ^ 2)) = B557.pev [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  unfold vI20
  unfold a
  rw [chart_p, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_rowA (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * Ar (2 * z / (1 + z ^ 2)) 19 k =
      (if k = 2 then B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z else 0) +
      (if k = 11 then B557.pev [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] z else 0) +
      (if k = 12 then B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z else 0) +
      (if k = 19 then B557.pev [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] z else 0) := by
  rw [Ar_row]
  simp only [mul_add, mul_ite, mul_zero, clearA_2 z hz0 hz1, clearA_11 z hz0 hz1, clearA_12 z hz0 hz1, clearA_19 z hz0 hz1]

theorem clear_rowI (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * Ai (2 * z / (1 + z ^ 2)) 19 k =
      (if k = 10 then B557.pev [0, 0, -864, 0, -4032, 0, -672, 0, 11136, 0, -672, 0, -4032, 0, -864, 0, 0] z else 0) +
      (if k = 20 then B557.pev [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] z else 0) := by
  rw [Ai_row]
  simp only [mul_add, mul_ite, mul_zero, clearI_10 z hz0 hz1, clearI_20 z hz0 hz1]

theorem qg19_0 : B557.pget B074.Q_n2g2 4 0 = [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] := by
  decide +kernel

theorem qg19_1 : B557.pget B074.Q_n2g2 4 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg19_2 : B557.pget B074.Q_n2g2 4 2 = [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] := by
  decide +kernel

theorem qg19_3 : B557.pget B074.Q_n2g2 4 3 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by
  decide +kernel

theorem qg19_4 : B557.pget B074.Q_n2g2 4 4 = [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] := by
  decide +kernel

theorem qg19_5 : B557.pget B074.Q_n2g2 4 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg19_6 : B557.pget B074.Q_n2g2 4 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg19_7 : B557.pget B074.Q_n2g2 4 7 = [0, 0, 864, 0, 4032, 0, 672, 0, -11136, 0, 672, 0, 4032, 0, 864, 0, 0] := by
  decide +kernel

theorem qg19_8 : B557.pget B074.Q_n2g2 4 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg19_9 : B557.pget B074.Q_n2g2 4 9 = [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] := by
  decide +kernel

theorem qg43_0 : B557.pget B074.Q_n2g1 9 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg43_1 : B557.pget B074.Q_n2g1 9 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg43_2 : B557.pget B074.Q_n2g1 9 2 = [0, 0, -864, 0, -4032, 0, -672, 0, 11136, 0, -672, 0, -4032, 0, -864, 0, 0] := by
  decide +kernel

theorem qg43_3 : B557.pget B074.Q_n2g1 9 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg43_4 : B557.pget B074.Q_n2g1 9 4 = [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] := by
  decide +kernel

theorem qg43_5 : B557.pget B074.Q_n2g1 9 5 = [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] := by
  decide +kernel

theorem qg43_6 : B557.pget B074.Q_n2g1 9 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg43_7 : B557.pget B074.Q_n2g1 9 7 = [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] := by
  decide +kernel

theorem qg43_8 : B557.pget B074.Q_n2g1 9 8 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by
  decide +kernel

theorem qg43_9 : B557.pget B074.Q_n2g1 9 9 = [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] := by
  decide +kernel

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 19) (Fin.castAdd 24 k) = lam z * Ar (2 * z / (1 + z ^ 2)) 19 k := by
  rw [clear_rowA z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg19_0, qg19_1, qg19_2, qg19_3, qg19_4, qg19_5, qg19_6, qg19_7, qg19_8, qg19_9] <;> ring

theorem quad_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 19) (Fin.natAdd 24 k) = -(lam z * Ai (2 * z / (1 + z ^ 2)) 19 k) := by
  rw [clear_rowI z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg19_0, qg19_1, qg19_2, qg19_3, qg19_4, qg19_5, qg19_6, qg19_7, qg19_8, qg19_9] <;> ring

theorem quad_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 19) (Fin.castAdd 24 k) = lam z * Ai (2 * z / (1 + z ^ 2)) 19 k := by
  rw [clear_rowI z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg43_0, qg43_1, qg43_2, qg43_3, qg43_4, qg43_5, qg43_6, qg43_7, qg43_8, qg43_9] <;> ring

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 19) (Fin.natAdd 24 k) = lam z * Ar (2 * z / (1 + z ^ 2)) 19 k := by
  rw [clear_rowA z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg43_0, qg43_1, qg43_2, qg43_3, qg43_4, qg43_5, qg43_6, qg43_7, qg43_8, qg43_9] <;> ring

end R19


theorem literal_low074_mode_2_row_19
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 19 ∨ i.val = 43) :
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
  intro idx tab Q h Fn' Mn' E' Er
  show qmat z i j = lam z * realify (E (2 * z / (1 + z ^ 2))) i j
  rcases hi with hi | hi
  · obtain rfl : i = Fin.castAdd 24 (19 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [realify_LL]; exact R19.quad_LL z hz0 hz1 k
    | right k => rw [realify_LR, mul_neg]; exact R19.quad_LR z hz0 hz1 k
  · obtain rfl : i = Fin.natAdd 24 (19 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [realify_RL]; exact R19.quad_RL z hz0 hz1 k
    | right k => rw [realify_RR]; exact R19.quad_RR z hz0 hz1 k


end CPhysLow074Mode2Rows18_19Clearing240
