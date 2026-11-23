import CPhysCurrentCoefficientDerivative146
import CPhysHalfAngleChart144
import CPhysRealification140
import B557Sound
import D074n2g4
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace CPhysRiccatiBlock4Algebra146
open KWCPhys363
open CPhysOutputHermitianSymmetries134 (lift)
abbrev CM := Matrix (Fin 24) (Fin 24) ℂ

theorem sum24 {α : Type*} [AddCommMonoid α] (f : Fin 24 → α) : (∑ i, f i) = f 0+ f 1+ f 2+ f 3+ f 4+ f 5+ f 6+ f 7+ f 8+ f 9+ f 10+ f 11+ f 12+ f 13+ f 14+ f 15+ f 16+ f 17+ f 18+ f 19+ f 20+ f 21+ f 22+ f 23 := by
  simp [add_assoc, Fin.sum_univ_succ]

noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf

noncomputable def Tt : Mat24 := kr Kmat2 adT

theorem x_col1 (i : Fin 24) : X i 1 = if i = 10 then 1 else (0) := by
  fin_cases i <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_col2 (i : Fin 24) : X i 2 = if i = 11 then 1 else (0) := by
  fin_cases i <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_col4 (i : Fin 24) : X i 4 = if i = 19 then -1 else (0) := by
  fin_cases i <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_col5 (i : Fin 24) : X i 5 = if i = 20 then -1 else (0) := by
  fin_cases i <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_col6 (i : Fin 24) : X i 6 = if i = 15 then 1 else (0) := by
  fin_cases i <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_col12 (i : Fin 24) : X i 12 = if i = 21 then 1 else (0) := by
  fin_cases i <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_col15 (i : Fin 24) : X i 15 = if i = 6 then -1 else (0) := by
  fin_cases i <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_col21 (i : Fin 24) : X i 21 = if i = 12 then -1 else (0) := by
  fin_cases i <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_col6 (i : Fin 24) : Y i 6 = if i = 12 then -1 else (0) := by
  fin_cases i <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_col21 (i : Fin 24) : Y i 21 = if i = 15 then -1 else (0) := by
  fin_cases i <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem g_col6 (i : Fin 24) : G i 6 = if i = 21 then -1 else (0) := by
  fin_cases i
  · change (KWCPhys363.j 0 2) * 1 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry0_2]
    norm_num
  · change (KWCPhys363.j 0 2) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry0_2]
    norm_num
  · change (KWCPhys363.j 0 2) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry0_2]
    norm_num
  · change (KWCPhys363.j 1 2) * 1 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry1_2]
    norm_num
  · change (KWCPhys363.j 1 2) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry1_2]
    norm_num
  · change (KWCPhys363.j 1 2) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry1_2]
    norm_num
  · change (KWCPhys363.j 2 2) * 1 + (1 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry2_2]
    norm_num
  · change (KWCPhys363.j 2 2) * 0 + (1 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry2_2]
    norm_num
  · change (KWCPhys363.j 2 2) * 0 + (1 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry2_2]
    norm_num
  · change (KWCPhys363.j 3 2) * 1 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry3_2]
    norm_num
  · change (KWCPhys363.j 3 2) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry3_2]
    norm_num
  · change (KWCPhys363.j 3 2) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry3_2]
    norm_num
  · change (KWCPhys363.j 4 2) * 1 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry4_2]
    norm_num
  · change (KWCPhys363.j 4 2) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry4_2]
    norm_num
  · change (KWCPhys363.j 4 2) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry4_2]
    norm_num
  · change (KWCPhys363.j 5 2) * 1 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry5_2]
    norm_num
  · change (KWCPhys363.j 5 2) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry5_2]
    norm_num
  · change (KWCPhys363.j 5 2) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry5_2]
    norm_num
  · change (KWCPhys363.j 6 2) * 1 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry6_2]
    norm_num
  · change (KWCPhys363.j 6 2) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry6_2]
    norm_num
  · change (KWCPhys363.j 6 2) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry6_2]
    norm_num
  · change (KWCPhys363.j 7 2) * 1 + (0 : ℝ) * 0 = -1
    rw [KWCPhysFrame007.j_entry7_2]
    norm_num
  · change (KWCPhys363.j 7 2) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry7_2]
    norm_num
  · change (KWCPhys363.j 7 2) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry7_2]
    norm_num

theorem g_col21 (i : Fin 24) : G i 21 = if i = 6 then 1 else (0) := by
  fin_cases i
  · change (KWCPhys363.j 0 7) * 1 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry0_7]
    norm_num
  · change (KWCPhys363.j 0 7) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry0_7]
    norm_num
  · change (KWCPhys363.j 0 7) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry0_7]
    norm_num
  · change (KWCPhys363.j 1 7) * 1 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry1_7]
    norm_num
  · change (KWCPhys363.j 1 7) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry1_7]
    norm_num
  · change (KWCPhys363.j 1 7) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry1_7]
    norm_num
  · change (KWCPhys363.j 2 7) * 1 + (0 : ℝ) * 0 = 1
    rw [KWCPhysFrame007.j_entry2_7]
    norm_num
  · change (KWCPhys363.j 2 7) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry2_7]
    norm_num
  · change (KWCPhys363.j 2 7) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry2_7]
    norm_num
  · change (KWCPhys363.j 3 7) * 1 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry3_7]
    norm_num
  · change (KWCPhys363.j 3 7) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry3_7]
    norm_num
  · change (KWCPhys363.j 3 7) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry3_7]
    norm_num
  · change (KWCPhys363.j 4 7) * 1 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry4_7]
    norm_num
  · change (KWCPhys363.j 4 7) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry4_7]
    norm_num
  · change (KWCPhys363.j 4 7) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry4_7]
    norm_num
  · change (KWCPhys363.j 5 7) * 1 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry5_7]
    norm_num
  · change (KWCPhys363.j 5 7) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry5_7]
    norm_num
  · change (KWCPhys363.j 5 7) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry5_7]
    norm_num
  · change (KWCPhys363.j 6 7) * 1 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry6_7]
    norm_num
  · change (KWCPhys363.j 6 7) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry6_7]
    norm_num
  · change (KWCPhys363.j 6 7) * 0 + (0 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry6_7]
    norm_num
  · change (KWCPhys363.j 7 7) * 1 + (1 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry7_7]
    norm_num
  · change (KWCPhys363.j 7 7) * 0 + (1 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry7_7]
    norm_num
  · change (KWCPhys363.j 7 7) * 0 + (1 : ℝ) * 0 = 0
    rw [KWCPhysFrame007.j_entry7_7]
    norm_num

theorem l_col6 (i : Fin 24) : L i 6 = 0 := by
  fin_cases i <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_col21 (i : Fin 24) : L i 21 = 0 := by
  fin_cases i <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_col6 (i : Fin 24) : Tx i 6 = if i = 1 then -1 else (if i = 5 then -1 else (0)) := by
  fin_cases i <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_col21 (i : Fin 24) : Tx i 21 = if i = 2 then -1 else (if i = 4 then 1 else (0)) := by
  fin_cases i <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_col6 (i : Fin 24) : Tt i 6 = 0 := by
  fin_cases i <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_col21 (i : Fin 24) : Tt i 21 = 0 := by
  fin_cases i <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem xy_col6 (i : Fin 24) : (X * Y) i 6 = if i = 21 then -1 else (0) := by
  simp [Matrix.mul_apply, y_col6, sum24, x_col12, x_col15, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  split_ifs <;> norm_num

theorem xy_col21 (i : Fin 24) : (X * Y) i 21 = if i = 6 then 1 else (0) := by
  simp [Matrix.mul_apply, y_col21, sum24, x_col12, x_col15, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  split_ifs <;> norm_num

noncomputable def B4 (h : ℝ) : Mat24 := (M h).transpose * C h
noncomputable def R4 (h : ℝ) : Mat24 :=
  B4 h * (G + a h • L) + (M h).transpose * V0 h - (1 / 2 : ℝ) • 1
noncomputable def Z4 (h : ℝ) : CM := fun i j =>
  (R4 h i j : ℂ) + Complex.I * 2 * (B4 h i j : ℂ)
noncomputable def K4 (h : ℝ) : CM := (s h : ℂ) • (lift X * Z4 h)
noncomputable def v (h : ℝ) : ℝ := p h / (h * q h)
theorem b_formula (h : ℝ) (hs : s h ≠ 0) : B4 h = (h / s h) • Y - X * Y :=
  CPhysOutputHermitianSymmetries134.B_formula h hs
theorem b_col6 (h : ℝ) (hs : s h ≠ 0) (i : Fin 24) :
    B4 h i 6 = (h / s h) * (if i = 12 then -1 else 0) - (if i = 21 then -1 else 0) := by
  rw [b_formula h hs]
  simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, y_col6, xy_col6]
theorem b_col21 (h : ℝ) (hs : s h ≠ 0) (i : Fin 24) :
    B4 h i 21 = (h / s h) * (if i = 15 then -1 else 0) - (if i = 6 then 1 else 0) := by
  rw [b_formula h hs]
  simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, y_col21, xy_col21]
theorem v_col6 (h : ℝ) (i : Fin 24) : V0 h i 6 =
    v h * (if i = 1 then -1 else if i = 5 then -1 else 0) := by
  change v h * Tx i 6 + ((1 + 3 * h^2) / (h * q h)) * Tt i 6 = _
  simp [tx_col6, tt_col6]
theorem v_col21 (h : ℝ) (i : Fin 24) : V0 h i 21 =
    v h * (if i = 2 then -1 else if i = 4 then 1 else 0) := by
  change v h * Tx i 21 + ((1 + 3 * h^2) / (h * q h)) * Tt i 21 = _
  simp [tx_col21, tt_col21]
theorem bg_col6 (h : ℝ) (i : Fin 24) : (B4 h * (G + a h • L)) i 6 = -B4 h i 21 := by
  simp [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    g_col6, l_col6, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem bg_col21 (h : ℝ) (i : Fin 24) : (B4 h * (G + a h • L)) i 21 = B4 h i 6 := by
  simp [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    g_col21, l_col21, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
theorem mtv_col6 (h : ℝ) (i : Fin 24) : ((M h).transpose * V0 h) i 6 =
    h * V0 h i 6 - s h * (v h * (-X i 1 - X i 5)) := by
  rw [CPhysOutputHermitianSymmetries134.M_transpose, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    v_col6, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring_nf <;> simp
theorem mtv_col21 (h : ℝ) (i : Fin 24) : ((M h).transpose * V0 h) i 21 =
    h * V0 h i 21 - s h * (v h * (-X i 2 + X i 4)) := by
  rw [CPhysOutputHermitianSymmetries134.M_transpose, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    v_col21, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  <;> ring_nf <;> simp
theorem r_col6 (h : ℝ) (hs : s h ≠ 0) (i : Fin 24) : R4 h i 6 =
    (if i = 6 then (1 / 2 : ℝ) else 0) +
    (h / s h) * (if i = 15 then 1 else 0) +
    (h * v h) * (if i = 1 then -1 else if i = 5 then -1 else 0) +
    (s h * v h) * (if i = 10 then 1 else if i = 20 then -1 else 0) := by
  simp only [R4, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    bg_col6, mtv_col6, v_col6, x_col1, x_col5, b_col21 h hs, Matrix.one_apply]
  fin_cases i <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem r_col21 (h : ℝ) (hs : s h ≠ 0) (i : Fin 24) : R4 h i 21 =
    (if i = 21 then (1 / 2 : ℝ) else 0) +
    (h / s h) * (if i = 12 then -1 else 0) +
    (h * v h) * (if i = 2 then -1 else if i = 4 then 1 else 0) +
    (s h * v h) * (if i = 11 then 1 else if i = 19 then 1 else 0) := by
  simp only [R4, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    bg_col21, mtv_col21, v_col21, x_col2, x_col4, b_col6 h hs, Matrix.one_apply]
  fin_cases i <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
end CPhysRiccatiBlock4Algebra146
