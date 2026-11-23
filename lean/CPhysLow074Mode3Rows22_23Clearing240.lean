import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows22_23Clearing240

theorem slotA_22 : slot (22 : Fin 24) = 7 := rfl
theorem slotA_23 : slot (23 : Fin 24) = 7 := rfl
theorem slotA_7 : slot (7 : Fin 24) = 2 := rfl
theorem slotA_8 : slot (8 : Fin 24) = 2 := rfl


theorem vr_Nx_0 : (![3,6,5,0,7,2,1,4] : Fin 8 → Fin 8) 0 = 3 := rfl
theorem vs_Nx_0 : (![-1,1,-1,1,-1,1,-1,1] : Fin 8 → ℝ) 0 = -1 := rfl
theorem vr_Nx_1 : (![3,6,5,0,7,2,1,4] : Fin 8 → Fin 8) 1 = 6 := rfl
theorem vs_Nx_1 : (![-1,1,-1,1,-1,1,-1,1] : Fin 8 → ℝ) 1 = 1 := rfl
theorem vr_Nx_2 : (![3,6,5,0,7,2,1,4] : Fin 8 → Fin 8) 2 = 5 := rfl
theorem vs_Nx_2 : (![-1,1,-1,1,-1,1,-1,1] : Fin 8 → ℝ) 2 = -1 := rfl
theorem vr_Nx_3 : (![3,6,5,0,7,2,1,4] : Fin 8 → Fin 8) 3 = 0 := rfl
theorem vs_Nx_3 : (![-1,1,-1,1,-1,1,-1,1] : Fin 8 → ℝ) 3 = 1 := rfl
theorem vr_Nx_4 : (![3,6,5,0,7,2,1,4] : Fin 8 → Fin 8) 4 = 7 := rfl
theorem vs_Nx_4 : (![-1,1,-1,1,-1,1,-1,1] : Fin 8 → ℝ) 4 = -1 := rfl
theorem vr_Nx_5 : (![3,6,5,0,7,2,1,4] : Fin 8 → Fin 8) 5 = 2 := rfl
theorem vs_Nx_5 : (![-1,1,-1,1,-1,1,-1,1] : Fin 8 → ℝ) 5 = 1 := rfl
theorem vr_Nx_6 : (![3,6,5,0,7,2,1,4] : Fin 8 → Fin 8) 6 = 1 := rfl
theorem vs_Nx_6 : (![-1,1,-1,1,-1,1,-1,1] : Fin 8 → ℝ) 6 = -1 := rfl
theorem vr_Nx_7 : (![3,6,5,0,7,2,1,4] : Fin 8 → Fin 8) 7 = 4 := rfl
theorem vs_Nx_7 : (![-1,1,-1,1,-1,1,-1,1] : Fin 8 → ℝ) 7 = 1 := rfl
theorem vr_Nw_0 : (![6,3,4,1,2,7,0,5] : Fin 8 → Fin 8) 0 = 6 := rfl
theorem vs_Nw_0 : (![-1,-1,1,1,-1,-1,1,1] : Fin 8 → ℝ) 0 = -1 := rfl
theorem vr_Nw_1 : (![6,3,4,1,2,7,0,5] : Fin 8 → Fin 8) 1 = 3 := rfl
theorem vs_Nw_1 : (![-1,-1,1,1,-1,-1,1,1] : Fin 8 → ℝ) 1 = -1 := rfl
theorem vr_Nw_2 : (![6,3,4,1,2,7,0,5] : Fin 8 → Fin 8) 2 = 4 := rfl
theorem vs_Nw_2 : (![-1,-1,1,1,-1,-1,1,1] : Fin 8 → ℝ) 2 = 1 := rfl
theorem vr_Nw_3 : (![6,3,4,1,2,7,0,5] : Fin 8 → Fin 8) 3 = 1 := rfl
theorem vs_Nw_3 : (![-1,-1,1,1,-1,-1,1,1] : Fin 8 → ℝ) 3 = 1 := rfl
theorem vr_Nw_4 : (![6,3,4,1,2,7,0,5] : Fin 8 → Fin 8) 4 = 2 := rfl
theorem vs_Nw_4 : (![-1,-1,1,1,-1,-1,1,1] : Fin 8 → ℝ) 4 = -1 := rfl
theorem vr_Nw_5 : (![6,3,4,1,2,7,0,5] : Fin 8 → Fin 8) 5 = 7 := rfl
theorem vs_Nw_5 : (![-1,-1,1,1,-1,-1,1,1] : Fin 8 → ℝ) 5 = -1 := rfl
theorem vr_Nw_6 : (![6,3,4,1,2,7,0,5] : Fin 8 → Fin 8) 6 = 0 := rfl
theorem vs_Nw_6 : (![-1,-1,1,1,-1,-1,1,1] : Fin 8 → ℝ) 6 = 1 := rfl
theorem vr_Nw_7 : (![6,3,4,1,2,7,0,5] : Fin 8 → Fin 8) 7 = 5 := rfl
theorem vs_Nw_7 : (![-1,-1,1,1,-1,-1,1,1] : Fin 8 → ℝ) 7 = 1 := rfl
theorem vr_Kmat0_0 : (![7,2,1,4,3,6,5,0] : Fin 8 → Fin 8) 0 = 7 := rfl
theorem vs_Kmat0_0 : (![1,1,-1,1,-1,-1,1,-1] : Fin 8 → ℝ) 0 = 1 := rfl
theorem vr_Kmat0_1 : (![7,2,1,4,3,6,5,0] : Fin 8 → Fin 8) 1 = 2 := rfl
theorem vs_Kmat0_1 : (![1,1,-1,1,-1,-1,1,-1] : Fin 8 → ℝ) 1 = 1 := rfl
theorem vr_Kmat0_2 : (![7,2,1,4,3,6,5,0] : Fin 8 → Fin 8) 2 = 1 := rfl
theorem vs_Kmat0_2 : (![1,1,-1,1,-1,-1,1,-1] : Fin 8 → ℝ) 2 = -1 := rfl
theorem vr_Kmat0_3 : (![7,2,1,4,3,6,5,0] : Fin 8 → Fin 8) 3 = 4 := rfl
theorem vs_Kmat0_3 : (![1,1,-1,1,-1,-1,1,-1] : Fin 8 → ℝ) 3 = 1 := rfl
theorem vr_Kmat0_4 : (![7,2,1,4,3,6,5,0] : Fin 8 → Fin 8) 4 = 3 := rfl
theorem vs_Kmat0_4 : (![1,1,-1,1,-1,-1,1,-1] : Fin 8 → ℝ) 4 = -1 := rfl
theorem vr_Kmat0_5 : (![7,2,1,4,3,6,5,0] : Fin 8 → Fin 8) 5 = 6 := rfl
theorem vs_Kmat0_5 : (![1,1,-1,1,-1,-1,1,-1] : Fin 8 → ℝ) 5 = -1 := rfl
theorem vr_Kmat0_6 : (![7,2,1,4,3,6,5,0] : Fin 8 → Fin 8) 6 = 5 := rfl
theorem vs_Kmat0_6 : (![1,1,-1,1,-1,-1,1,-1] : Fin 8 → ℝ) 6 = 1 := rfl
theorem vr_Kmat0_7 : (![7,2,1,4,3,6,5,0] : Fin 8 → Fin 8) 7 = 0 := rfl
theorem vs_Kmat0_7 : (![1,1,-1,1,-1,-1,1,-1] : Fin 8 → ℝ) 7 = -1 := rfl
theorem vr_Kmat1_0 : (![2,7,0,5,6,3,4,1] : Fin 8 → Fin 8) 0 = 2 := rfl
theorem vs_Kmat1_0 : (![-1,1,1,1,1,-1,-1,-1] : Fin 8 → ℝ) 0 = -1 := rfl
theorem vr_Kmat1_1 : (![2,7,0,5,6,3,4,1] : Fin 8 → Fin 8) 1 = 7 := rfl
theorem vs_Kmat1_1 : (![-1,1,1,1,1,-1,-1,-1] : Fin 8 → ℝ) 1 = 1 := rfl
theorem vr_Kmat1_2 : (![2,7,0,5,6,3,4,1] : Fin 8 → Fin 8) 2 = 0 := rfl
theorem vs_Kmat1_2 : (![-1,1,1,1,1,-1,-1,-1] : Fin 8 → ℝ) 2 = 1 := rfl
theorem vr_Kmat1_3 : (![2,7,0,5,6,3,4,1] : Fin 8 → Fin 8) 3 = 5 := rfl
theorem vs_Kmat1_3 : (![-1,1,1,1,1,-1,-1,-1] : Fin 8 → ℝ) 3 = 1 := rfl
theorem vr_Kmat1_4 : (![2,7,0,5,6,3,4,1] : Fin 8 → Fin 8) 4 = 6 := rfl
theorem vs_Kmat1_4 : (![-1,1,1,1,1,-1,-1,-1] : Fin 8 → ℝ) 4 = 1 := rfl
theorem vr_Kmat1_5 : (![2,7,0,5,6,3,4,1] : Fin 8 → Fin 8) 5 = 3 := rfl
theorem vs_Kmat1_5 : (![-1,1,1,1,1,-1,-1,-1] : Fin 8 → ℝ) 5 = -1 := rfl
theorem vr_Kmat1_6 : (![2,7,0,5,6,3,4,1] : Fin 8 → Fin 8) 6 = 4 := rfl
theorem vs_Kmat1_6 : (![-1,1,1,1,1,-1,-1,-1] : Fin 8 → ℝ) 6 = -1 := rfl
theorem vr_Kmat1_7 : (![2,7,0,5,6,3,4,1] : Fin 8 → Fin 8) 7 = 1 := rfl
theorem vs_Kmat1_7 : (![-1,1,1,1,1,-1,-1,-1] : Fin 8 → ℝ) 7 = -1 := rfl
theorem vr_Kmat2_0 : (![1,0,7,6,5,4,3,2] : Fin 8 → Fin 8) 0 = 1 := rfl
theorem vs_Kmat2_0 : (![1,-1,1,1,-1,1,-1,-1] : Fin 8 → ℝ) 0 = 1 := rfl
theorem vr_Kmat2_1 : (![1,0,7,6,5,4,3,2] : Fin 8 → Fin 8) 1 = 0 := rfl
theorem vs_Kmat2_1 : (![1,-1,1,1,-1,1,-1,-1] : Fin 8 → ℝ) 1 = -1 := rfl
theorem vr_Kmat2_2 : (![1,0,7,6,5,4,3,2] : Fin 8 → Fin 8) 2 = 7 := rfl
theorem vs_Kmat2_2 : (![1,-1,1,1,-1,1,-1,-1] : Fin 8 → ℝ) 2 = 1 := rfl
theorem vr_Kmat2_3 : (![1,0,7,6,5,4,3,2] : Fin 8 → Fin 8) 3 = 6 := rfl
theorem vs_Kmat2_3 : (![1,-1,1,1,-1,1,-1,-1] : Fin 8 → ℝ) 3 = 1 := rfl
theorem vr_Kmat2_4 : (![1,0,7,6,5,4,3,2] : Fin 8 → Fin 8) 4 = 5 := rfl
theorem vs_Kmat2_4 : (![1,-1,1,1,-1,1,-1,-1] : Fin 8 → ℝ) 4 = -1 := rfl
theorem vr_Kmat2_5 : (![1,0,7,6,5,4,3,2] : Fin 8 → Fin 8) 5 = 4 := rfl
theorem vs_Kmat2_5 : (![1,-1,1,1,-1,1,-1,-1] : Fin 8 → ℝ) 5 = 1 := rfl
theorem vr_Kmat2_6 : (![1,0,7,6,5,4,3,2] : Fin 8 → Fin 8) 6 = 3 := rfl
theorem vs_Kmat2_6 : (![1,-1,1,1,-1,1,-1,-1] : Fin 8 → ℝ) 6 = -1 := rfl
theorem vr_Kmat2_7 : (![1,0,7,6,5,4,3,2] : Fin 8 → Fin 8) 7 = 2 := rfl
theorem vs_Kmat2_7 : (![1,-1,1,1,-1,1,-1,-1] : Fin 8 → ℝ) 7 = -1 := rfl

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


namespace R22


theorem L_row22 (k : Fin 24) : L 22 k = (if k = 23 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row7 (k : Fin 24) : L 7 k = (if k = 8 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row23 (k : Fin 24) : L 23 k = (if k = 22 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem j_row2 (m : Fin 8) : KWCPhys363.j 2 m = (if m = 7 then (1 : ℝ) else 0) := by
  fin_cases m <;> first
    | (simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, Fin.ext_iff] <;> norm_num; done)
    | (simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num [Fin.ext_iff]; done)

theorem j_row7 (m : Fin 8) : KWCPhys363.j 7 m = (if m = 2 then (-1 : ℝ) else 0) := by
  fin_cases m <;> first
    | (simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, Fin.ext_iff] <;> norm_num; done)
    | (simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num [Fin.ext_iff]; done)

theorem G_row22 (k : Fin 24) : G 22 k = (if k = 7 then (-1 : ℝ) else 0) + (if k = 23 then (-1 : ℝ) else 0) := by
  simp only [G, kr, Matrix.add_apply, L_row22, slotA_22, slotA_23, slotA_7, slotA_8, j_row2, j_row7]
  fin_cases k <;> norm_num [slot, fibre, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row7 (k : Fin 24) : G 7 k = (if k = 8 then (-1 : ℝ) else 0) + (if k = 22 then (1 : ℝ) else 0) := by
  simp only [G, kr, Matrix.add_apply, L_row7, slotA_22, slotA_23, slotA_7, slotA_8, j_row2, j_row7]
  fin_cases k <;> norm_num [slot, fibre, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row23 (k : Fin 24) : G 23 k = (if k = 8 then (-1 : ℝ) else 0) + (if k = 22 then (1 : ℝ) else 0) := by
  simp only [G, kr, Matrix.add_apply, L_row23, slotA_22, slotA_23, slotA_7, slotA_8, j_row2, j_row7]
  fin_cases k <;> norm_num [slot, fibre, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_col22 (k : Fin 24) : G k 22 = (if k = 7 then (1 : ℝ) else 0) + (if k = 23 then (1 : ℝ) else 0) := by
  have ht := congrFun (congrFun KWCPhysFrame007.G_skew 22) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, G_row22] at ht
  rw [ht]; split_ifs <;> norm_num

theorem L_col22 (k : Fin 24) : L k 22 = (if k = 23 then (1 : ℝ) else 0) := by
  have ht := congrFun (congrFun KWCPhysFrame007.L_skew 22) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, L_row22] at ht
  rw [ht]; split_ifs <;> norm_num

theorem mode3_row22 (v : ℝ) (k : Fin 24) : mode3 v 22 k =
    (if k = 22 then Complex.I * 3 else 0) + (if k = 7 then ((-1 : ℝ) : ℂ) else 0) + (if k = 23 then (((-1 : ℝ) + (-1 : ℝ) * v : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 22 with rfl | h22
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row22, L_row22]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 7 with rfl | h7
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row22, L_row22]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 23 with rfl | h23
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row22, L_row22]
    all_goals (try push_cast); all_goals (try ring)
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row22, L_row22, h22, h7, h23, Ne.symm h22, Ne.symm h7, Ne.symm h23, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem mode3_row7 (v : ℝ) (k : Fin 24) : mode3 v 7 k =
    (if k = 7 then Complex.I * 3 else 0) + (if k = 8 then (((-1 : ℝ) + (-1 : ℝ) * v : ℝ) : ℂ) else 0) + (if k = 22 then ((1 : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 7 with rfl | h7
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row7, L_row7]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 8 with rfl | h8
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row7, L_row7]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 22 with rfl | h22
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row7, L_row7]
    all_goals (try push_cast); all_goals (try ring)
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row7, L_row7, h7, h8, h22, Ne.symm h7, Ne.symm h8, Ne.symm h22, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem mode3_row23 (v : ℝ) (k : Fin 24) : mode3 v 23 k =
    (if k = 23 then Complex.I * 3 else 0) + (if k = 8 then ((-1 : ℝ) : ℂ) else 0) + (if k = 22 then (((1 : ℝ) + (1 : ℝ) * v : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 23 with rfl | h23
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row23, L_row23]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 8 with rfl | h8
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row23, L_row23]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 22 with rfl | h22
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row23, L_row23]
    all_goals (try push_cast); all_goals (try ring)
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row23, L_row23, h23, h8, h22, Ne.symm h23, Ne.symm h8, Ne.symm h22, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem mode3_col22 (v : ℝ) (k : Fin 24) : mode3 v k 22 =
    (if k = 22 then Complex.I * 3 else 0) + (if k = 7 then ((1 : ℝ) : ℂ) else 0) + (if k = 23 then (((1 : ℝ) + (1 : ℝ) * v : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 22 with rfl | h22
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col22, L_col22]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 7 with rfl | h7
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col22, L_col22]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 23 with rfl | h23
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col22, L_col22]
    all_goals (try push_cast); all_goals (try ring)
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col22, L_col22, h22, h7, h23, Ne.symm h22, Ne.symm h7, Ne.symm h23, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem Mn3_row22 (k : Fin 24) : Mn3 22 k =
    (if k = 22 then (3 : ℂ) else 0) + (if k = 7 then Complex.I else 0) + (if k = 23 then Complex.I else 0) := by
  rcases eq_or_ne k 22 with rfl | h22
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row22]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 7 with rfl | h7
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row22]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 23 with rfl | h23
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row22]
    all_goals (try push_cast); all_goals (try ring)
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row22, h22, h7, h23, Ne.symm h22, Ne.symm h7, Ne.symm h23, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem Mn3_row7 (k : Fin 24) : Mn3 7 k =
    (if k = 7 then (3 : ℂ) else 0) + (if k = 8 then Complex.I else 0) + (if k = 22 then -Complex.I else 0) := by
  rcases eq_or_ne k 7 with rfl | h7
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row7]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 8 with rfl | h8
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row7]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 22 with rfl | h22
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row7]
    all_goals (try push_cast); all_goals (try ring)
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row7, h7, h8, h22, Ne.symm h7, Ne.symm h8, Ne.symm h22, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem Mn3_row23 (k : Fin 24) : Mn3 23 k =
    (if k = 23 then (3 : ℂ) else 0) + (if k = 8 then Complex.I else 0) + (if k = 22 then -Complex.I else 0) := by
  rcases eq_or_ne k 23 with rfl | h23
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row23]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 8 with rfl | h8
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row23]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 22 with rfl | h22
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row23]
    all_goals (try push_cast); all_goals (try ring)
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row23, h23, h8, h22, Ne.symm h23, Ne.symm h8, Ne.symm h22, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem gram_row22 (v : ℝ) (k : Fin 24) :
    ((mode3 v).conjTranspose * mode3 v) 22 k =
      (if k = 7 then ((((6 : ℝ)) : ℝ) : ℂ) * Complex.I else 0) +
      (if k = 8 then ((((-2 : ℝ) + (-2 : ℝ) * v) : ℝ) : ℂ) else 0) +
      (if k = 22 then ((((11 : ℝ) + (2 : ℝ) * v + (1 : ℝ) * v ^ 2) : ℝ) : ℂ) else 0) +
      (if k = 23 then ((((6 : ℝ) + (6 : ℝ) * v) : ℝ) : ℂ) * Complex.I else 0) := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({22, 7, 23} : Finset (Fin 24)))]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Matrix.conjTranspose_apply, mode3_col22, mode3_row22, mode3_row7, mode3_row23]
    rcases eq_or_ne k 7 with rfl | h7
    · simp
      all_goals (try (apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring))
    rcases eq_or_ne k 8 with rfl | h8
    · simp
      all_goals (try (apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring))
    rcases eq_or_ne k 22 with rfl | h22
    · simp
      all_goals (try (apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring))
    rcases eq_or_ne k 23 with rfl | h23
    · simp
      all_goals (try (apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring))
    · simp [h7, h8, h22, h23]
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [Matrix.conjTranspose_apply, mode3_col22, hm.1, hm.2.1, hm.2.2]

theorem Mn3sq_row22 (k : Fin 24) : (Mn3 * Mn3) 22 k =
    (if k = 7 then ((((6 : ℝ)) : ℝ) : ℂ) * Complex.I else 0) +
    (if k = 8 then ((((-2 : ℝ)) : ℝ) : ℂ) else 0) +
    (if k = 22 then ((((11 : ℝ)) : ℝ) : ℂ) else 0) +
    (if k = 23 then ((((6 : ℝ)) : ℝ) : ℂ) * Complex.I else 0) := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({22, 7, 23} : Finset (Fin 24)))]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Mn3_row22, Mn3_row7, Mn3_row23]
    rcases eq_or_ne k 7 with rfl | h7
    · simp
      all_goals (try (apply Complex.ext <;> simp <;> ring))
    rcases eq_or_ne k 8 with rfl | h8
    · simp
      all_goals (try (apply Complex.ext <;> simp <;> ring))
    rcases eq_or_ne k 22 with rfl | h22
    · simp
      all_goals (try (apply Complex.ext <;> simp <;> ring))
    rcases eq_or_ne k 23 with rfl | h23
    · simp
      all_goals (try (apply Complex.ext <;> simp <;> ring))
    · simp [h7, h8, h22, h23]
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [Mn3_row22, hm.1, hm.2.1, hm.2.2]

theorem base_L_7 (k : Fin 24) : L 7 k = (if k = 8 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_9 (k : Fin 24) : L 9 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_16 (k : Fin 24) : L 16 k = (if k = 17 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_3 (k : Fin 24) : T 3 k = (if k = 8 then (1 : ℝ) else 0) + (if k = 22 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_8 (k : Fin 24) : T 8 k = (if k = 3 then (1 : ℝ) else 0) + (if k = 22 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_22 (k : Fin 24) : T 22 k = (if k = 3 then (-1 : ℝ) else 0) + (if k = 8 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_3 (k : Fin 24) : Tt 3 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_8 (k : Fin 24) : Tt 8 k = (if k = 22 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_13 (k : Fin 24) : Tt 13 k = (if k = 17 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_22 (k : Fin 24) : Tt 22 k = (if k = 8 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_13 (k : Fin 24) : Tx 13 k = (if k = 18 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_16 (k : Fin 24) : Tx 16 k = (if k = 9 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_17 (k : Fin 24) : Tx 17 k = (if k = 18 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_22 (k : Fin 24) : Tx 22 k = (if k = 3 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_22 (k : Fin 24) : X 22 k = (if k = 13 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_13 (k : Fin 24) : Y 13 k = (if k = 7 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_22 (k : Fin 24) : Y 22 k = (if k = 16 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 22 k =
    (if k = 22 then (2 : ℝ) else 0) := by
  simp [C4, Matrix.mul_apply, base_L_7, base_L_9, base_L_16, base_T_3, base_T_8, base_T_22, base_Tt_3, base_Tt_8, base_Tt_13, base_Tt_22, base_Tx_13, base_Tx_16, base_Tx_17, base_Tx_22, base_X_22, base_Y_13, base_Y_22,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c2_row (k : Fin 24) : C2 22 k =
    (if k = 22 then (8 : ℝ) else 0) := by
  simp [C2, Matrix.mul_apply, base_L_7, base_L_9, base_L_16, base_T_3, base_T_8, base_T_22, base_Tt_3, base_Tt_8, base_Tt_13, base_Tt_22, base_Tx_13, base_Tx_16, base_Tx_17, base_Tx_22, base_X_22, base_Y_13, base_Y_22,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c1_row (k : Fin 24) : C1 22 k =
    0 := by
  simp [C1, Matrix.mul_apply, base_L_7, base_L_9, base_L_16, base_T_3, base_T_8, base_T_22, base_Tt_3, base_Tt_8, base_Tt_13, base_Tt_22, base_Tx_13, base_Tx_16, base_Tx_17, base_Tx_22, base_X_22, base_Y_13, base_Y_22,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c0_row (k : Fin 24) : C0 22 k =
    (if k = 22 then (16 : ℝ) else 0) := by
  simp [C0, Matrix.mul_apply, base_L_7, base_L_9, base_L_16, base_T_3, base_T_8, base_T_22, base_Tt_3, base_Tt_8, base_Tt_13, base_Tt_22, base_Tx_13, base_Tx_16, base_Tx_17, base_Tx_22, base_X_22, base_Y_13, base_Y_22,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem litN_row (h r : ℝ) (k : Fin 24) :
    ZPN209.litN h r 22 k =
      (if k = 22 then r ^ 4 * (2 : ℝ) + r ^ 2 * h ^ 2 * (8 : ℝ) + h ^ 4 * (16 : ℝ) else 0) := by
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c4_row, c2_row, c1_row, c0_row]
  rcases eq_or_ne k 22 with rfl | h22
  · simp
    all_goals (try ring)
  · simp [h22]

noncomputable def rr (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 22 then (p h)⁻¹ * ((11 : ℝ) + (2 : ℝ) * (a h) + (1 : ℝ) * (a h) ^ 2) + (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * (2 : ℝ) + (s h) ^ 2 * h ^ 2 * (8 : ℝ) + h ^ 4 * (16 : ℝ)) + 1 / (4 * h ^ 2) + (6 : ℝ) + -(h ^ 2 / p h * ((11 : ℝ))) else 0) +
  (if k = 8 then (p h)⁻¹ * ((-2 : ℝ) + (-2 : ℝ) * (a h)) + -(h ^ 2 / p h * ((-2 : ℝ))) else 0)

noncomputable def ri (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 7 then (p h)⁻¹ * ((6 : ℝ)) + (2 : ℝ) + -(h ^ 2 / p h * ((6 : ℝ))) else 0) +
  (if k = 23 then (p h)⁻¹ * ((6 : ℝ) + (6 : ℝ) * (a h)) + (2 : ℝ) + -(h ^ 2 / p h * ((6 : ℝ))) else 0)

theorem resid_row22 (h : ℝ) (k : Fin 24) :
    resid h 22 k = ((rr h k : ℝ) : ℂ) + ((ri h k : ℝ) : ℂ) * Complex.I := by
  simp only [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_row22, Mn3_row22, Mn3sq_row22, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, rr, ri]
  rcases eq_or_ne k 22 with rfl | h22
  · simp
    all_goals (try push_cast)
    all_goals (try ring)
  rcases eq_or_ne k 8 with rfl | h8
  · simp
    all_goals (try push_cast)
    all_goals (try ring)
  rcases eq_or_ne k 7 with rfl | h7
  · simp
    all_goals (try push_cast)
    all_goals (try ring)
  rcases eq_or_ne k 23 with rfl | h23
  · simp
    all_goals (try push_cast)
    all_goals (try ring)
  · simp [h22, h8, h7, h23, Ne.symm h22]

theorem realify_LL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 22) (Fin.castAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row22]
  simp

theorem realify_LR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 22) (Fin.natAdd 24 k) = -ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row22]
  simp

theorem realify_RL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 22) (Fin.castAdd 24 k) = ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row22]
  simp

theorem realify_RR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 22) (Fin.natAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row22]
  simp

theorem clear_re_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 22 = B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((22 : Fin 24) = 8) by decide, if_false, zero_add, add_zero]
  try unfold a
  try rw [chart_p]
  try rw [chart_q]
  try rw [chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_re_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 8 = B557.pev [0, 0, 288, 0, 576, 0, -800, 0, -128, 0, -800, 0, 576, 0, 288, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((8 : Fin 24) = 22) by decide, if_false, zero_add, add_zero]
  try unfold a
  try rw [chart_p]
  try rw [chart_q]
  try rw [chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_im_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 7 = B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [ri, if_true, show ¬((7 : Fin 24) = 23) by decide, if_false, zero_add, add_zero]
  try unfold a
  try rw [chart_p]
  try rw [chart_q]
  try rw [chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_im_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 23 = B557.pev [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [ri, if_true, show ¬((23 : Fin 24) = 7) by decide, if_false, zero_add, add_zero]
  try unfold a
  try rw [chart_p]
  try rw [chart_q]
  try rw [chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_row_re (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      (if k = 22 then B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z else 0) +
      (if k = 8 then B557.pev [0, 0, 288, 0, 576, 0, -800, 0, -128, 0, -800, 0, 576, 0, 288, 0, 0] z else 0) := by
  rcases eq_or_ne k 22 with rfl | h22
  · rw [clear_re_22 z hz0 hz1]; simp
  rcases eq_or_ne k 8 with rfl | h8
  · rw [clear_re_8 z hz0 hz1]; simp
  simp [rr, h22, h8]

theorem clear_row_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * ri (2 * z / (1 + z ^ 2)) k =
      (if k = 7 then B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z else 0) +
      (if k = 23 then B557.pev [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] z else 0) := by
  rcases eq_or_ne k 7 with rfl | h7
  · rw [clear_im_7 z hz0 hz1]; simp
  rcases eq_or_ne k 23 with rfl | h23
  · rw [clear_im_23 z hz0 hz1]; simp
  simp [ri, h7, h23]

theorem qg22_0 : B557.pget B074.Q_n3g6 1 0 = [0, 0, 288, 0, 576, 0, -800, 0, -128, 0, -800, 0, 576, 0, 288, 0, 0] := by
  decide +kernel

theorem qg22_1 : B557.pget B074.Q_n3g6 1 1 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by
  decide +kernel

theorem qg22_2 : B557.pget B074.Q_n3g6 1 2 = [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] := by
  decide +kernel

theorem qg22_3 : B557.pget B074.Q_n3g6 1 3 = [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] := by
  decide +kernel

theorem qg46_0 : B557.pget B074.Q_n3g5 3 0 = [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] := by
  decide +kernel

theorem qg46_1 : B557.pget B074.Q_n3g5 3 1 = [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] := by
  decide +kernel

theorem qg46_2 : B557.pget B074.Q_n3g5 3 2 = [0, 0, 288, 0, 576, 0, -800, 0, -128, 0, -800, 0, 576, 0, 288, 0, 0] := by
  decide +kernel

theorem qg46_3 : B557.pget B074.Q_n3g5 3 3 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by
  decide +kernel

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 22) (Fin.castAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_re z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg22_0, qg22_1, qg22_2, qg22_3] <;> ring

theorem quad_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 22) (Fin.natAdd 24 k) = -(lam z * ri (2 * z / (1 + z ^ 2)) k) := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg22_0, qg22_1, qg22_2, qg22_3] <;> ring

theorem quad_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 22) (Fin.castAdd 24 k) = lam z * ri (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg46_0, qg46_1, qg46_2, qg46_3] <;> ring

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 22) (Fin.natAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_re z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg46_0, qg46_1, qg46_2, qg46_3] <;> ring

end R22


theorem literal_low074_mode_3_row_22
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 22 ∨ i.val = 46) :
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
  · obtain rfl : i = Fin.castAdd 24 (22 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R22.realify_LL]; exact R22.quad_LL z hz0 hz1 k
    | right k => rw [R22.realify_LR, mul_neg]; exact R22.quad_LR z hz0 hz1 k
  · obtain rfl : i = Fin.natAdd 24 (22 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R22.realify_RL]; exact R22.quad_RL z hz0 hz1 k
    | right k => rw [R22.realify_RR]; exact R22.quad_RR z hz0 hz1 k


namespace R23


theorem L_row23 (k : Fin 24) : L 23 k = (if k = 22 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row8 (k : Fin 24) : L 8 k = (if k = 7 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row22 (k : Fin 24) : L 22 k = (if k = 23 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem j_row2 (m : Fin 8) : KWCPhys363.j 2 m = (if m = 7 then (1 : ℝ) else 0) := by
  fin_cases m <;> first
    | (simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, Fin.ext_iff] <;> norm_num; done)
    | (simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num [Fin.ext_iff]; done)

theorem j_row7 (m : Fin 8) : KWCPhys363.j 7 m = (if m = 2 then (-1 : ℝ) else 0) := by
  fin_cases m <;> first
    | (simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, Fin.ext_iff] <;> norm_num; done)
    | (simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num [Fin.ext_iff]; done)

theorem G_row23 (k : Fin 24) : G 23 k = (if k = 8 then (-1 : ℝ) else 0) + (if k = 22 then (1 : ℝ) else 0) := by
  simp only [G, kr, Matrix.add_apply, L_row23, slotA_22, slotA_23, slotA_7, slotA_8, j_row2, j_row7]
  fin_cases k <;> norm_num [slot, fibre, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row8 (k : Fin 24) : G 8 k = (if k = 7 then (1 : ℝ) else 0) + (if k = 23 then (1 : ℝ) else 0) := by
  simp only [G, kr, Matrix.add_apply, L_row8, slotA_22, slotA_23, slotA_7, slotA_8, j_row2, j_row7]
  fin_cases k <;> norm_num [slot, fibre, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row22 (k : Fin 24) : G 22 k = (if k = 7 then (-1 : ℝ) else 0) + (if k = 23 then (-1 : ℝ) else 0) := by
  simp only [G, kr, Matrix.add_apply, L_row22, slotA_22, slotA_23, slotA_7, slotA_8, j_row2, j_row7]
  fin_cases k <;> norm_num [slot, fibre, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_col23 (k : Fin 24) : G k 23 = (if k = 8 then (1 : ℝ) else 0) + (if k = 22 then (-1 : ℝ) else 0) := by
  have ht := congrFun (congrFun KWCPhysFrame007.G_skew 23) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, G_row23] at ht
  rw [ht]; split_ifs <;> norm_num

theorem L_col23 (k : Fin 24) : L k 23 = (if k = 22 then (-1 : ℝ) else 0) := by
  have ht := congrFun (congrFun KWCPhysFrame007.L_skew 23) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, L_row23] at ht
  rw [ht]; split_ifs <;> norm_num

theorem mode3_row23 (v : ℝ) (k : Fin 24) : mode3 v 23 k =
    (if k = 23 then Complex.I * 3 else 0) + (if k = 8 then ((-1 : ℝ) : ℂ) else 0) + (if k = 22 then (((1 : ℝ) + (1 : ℝ) * v : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 23 with rfl | h23
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row23, L_row23]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 8 with rfl | h8
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row23, L_row23]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 22 with rfl | h22
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row23, L_row23]
    all_goals (try push_cast); all_goals (try ring)
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row23, L_row23, h23, h8, h22, Ne.symm h23, Ne.symm h8, Ne.symm h22, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem mode3_row8 (v : ℝ) (k : Fin 24) : mode3 v 8 k =
    (if k = 8 then Complex.I * 3 else 0) + (if k = 7 then (((1 : ℝ) + (1 : ℝ) * v : ℝ) : ℂ) else 0) + (if k = 23 then ((1 : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 8 with rfl | h8
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row8, L_row8]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 7 with rfl | h7
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row8, L_row8]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 23 with rfl | h23
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row8, L_row8]
    all_goals (try push_cast); all_goals (try ring)
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row8, L_row8, h8, h7, h23, Ne.symm h8, Ne.symm h7, Ne.symm h23, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem mode3_row22 (v : ℝ) (k : Fin 24) : mode3 v 22 k =
    (if k = 22 then Complex.I * 3 else 0) + (if k = 7 then ((-1 : ℝ) : ℂ) else 0) + (if k = 23 then (((-1 : ℝ) + (-1 : ℝ) * v : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 22 with rfl | h22
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row22, L_row22]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 7 with rfl | h7
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row22, L_row22]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 23 with rfl | h23
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row22, L_row22]
    all_goals (try push_cast); all_goals (try ring)
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row22, L_row22, h22, h7, h23, Ne.symm h22, Ne.symm h7, Ne.symm h23, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem mode3_col23 (v : ℝ) (k : Fin 24) : mode3 v k 23 =
    (if k = 23 then Complex.I * 3 else 0) + (if k = 8 then ((1 : ℝ) : ℂ) else 0) + (if k = 22 then (((-1 : ℝ) + (-1 : ℝ) * v : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 23 with rfl | h23
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col23, L_col23]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 8 with rfl | h8
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col23, L_col23]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 22 with rfl | h22
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col23, L_col23]
    all_goals (try push_cast); all_goals (try ring)
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col23, L_col23, h23, h8, h22, Ne.symm h23, Ne.symm h8, Ne.symm h22, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem Mn3_row23 (k : Fin 24) : Mn3 23 k =
    (if k = 23 then (3 : ℂ) else 0) + (if k = 8 then Complex.I else 0) + (if k = 22 then -Complex.I else 0) := by
  rcases eq_or_ne k 23 with rfl | h23
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row23]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 8 with rfl | h8
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row23]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 22 with rfl | h22
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row23]
    all_goals (try push_cast); all_goals (try ring)
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row23, h23, h8, h22, Ne.symm h23, Ne.symm h8, Ne.symm h22, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem Mn3_row8 (k : Fin 24) : Mn3 8 k =
    (if k = 8 then (3 : ℂ) else 0) + (if k = 7 then -Complex.I else 0) + (if k = 23 then -Complex.I else 0) := by
  rcases eq_or_ne k 8 with rfl | h8
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row8]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 7 with rfl | h7
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row8]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 23 with rfl | h23
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row8]
    all_goals (try push_cast); all_goals (try ring)
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row8, h8, h7, h23, Ne.symm h8, Ne.symm h7, Ne.symm h23, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem Mn3_row22 (k : Fin 24) : Mn3 22 k =
    (if k = 22 then (3 : ℂ) else 0) + (if k = 7 then Complex.I else 0) + (if k = 23 then Complex.I else 0) := by
  rcases eq_or_ne k 22 with rfl | h22
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row22]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 7 with rfl | h7
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row22]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 23 with rfl | h23
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row22]
    all_goals (try push_cast); all_goals (try ring)
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row22, h22, h7, h23, Ne.symm h22, Ne.symm h7, Ne.symm h23, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem gram_row23 (v : ℝ) (k : Fin 24) :
    ((mode3 v).conjTranspose * mode3 v) 23 k =
      (if k = 7 then ((((2 : ℝ) + (2 : ℝ) * v) : ℝ) : ℂ) else 0) +
      (if k = 8 then ((((6 : ℝ)) : ℝ) : ℂ) * Complex.I else 0) +
      (if k = 22 then ((((-6 : ℝ) + (-6 : ℝ) * v) : ℝ) : ℂ) * Complex.I else 0) +
      (if k = 23 then ((((11 : ℝ) + (2 : ℝ) * v + (1 : ℝ) * v ^ 2) : ℝ) : ℂ) else 0) := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({23, 8, 22} : Finset (Fin 24)))]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Matrix.conjTranspose_apply, mode3_col23, mode3_row23, mode3_row8, mode3_row22]
    rcases eq_or_ne k 7 with rfl | h7
    · simp
      all_goals (try (apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring))
    rcases eq_or_ne k 8 with rfl | h8
    · simp
      all_goals (try (apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring))
    rcases eq_or_ne k 22 with rfl | h22
    · simp
      all_goals (try (apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring))
    rcases eq_or_ne k 23 with rfl | h23
    · simp
      all_goals (try (apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring))
    · simp [h7, h8, h22, h23]
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [Matrix.conjTranspose_apply, mode3_col23, hm.1, hm.2.1, hm.2.2]

theorem Mn3sq_row23 (k : Fin 24) : (Mn3 * Mn3) 23 k =
    (if k = 7 then ((((2 : ℝ)) : ℝ) : ℂ) else 0) +
    (if k = 8 then ((((6 : ℝ)) : ℝ) : ℂ) * Complex.I else 0) +
    (if k = 22 then ((((-6 : ℝ)) : ℝ) : ℂ) * Complex.I else 0) +
    (if k = 23 then ((((11 : ℝ)) : ℝ) : ℂ) else 0) := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({23, 8, 22} : Finset (Fin 24)))]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Mn3_row23, Mn3_row8, Mn3_row22]
    rcases eq_or_ne k 7 with rfl | h7
    · simp
      all_goals (try (apply Complex.ext <;> simp <;> ring))
    rcases eq_or_ne k 8 with rfl | h8
    · simp
      all_goals (try (apply Complex.ext <;> simp <;> ring))
    rcases eq_or_ne k 22 with rfl | h22
    · simp
      all_goals (try (apply Complex.ext <;> simp <;> ring))
    rcases eq_or_ne k 23 with rfl | h23
    · simp
      all_goals (try (apply Complex.ext <;> simp <;> ring))
    · simp [h7, h8, h22, h23]
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [Mn3_row23, hm.1, hm.2.1, hm.2.2]

theorem base_L_8 (k : Fin 24) : L 8 k = (if k = 7 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_17 (k : Fin 24) : L 17 k = (if k = 16 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_18 (k : Fin 24) : L 18 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_0 (k : Fin 24) : T 0 k = (if k = 7 then (1 : ℝ) else 0) + (if k = 23 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_7 (k : Fin 24) : T 7 k = (if k = 0 then (1 : ℝ) else 0) + (if k = 23 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_23 (k : Fin 24) : T 23 k = (if k = 0 then (1 : ℝ) else 0) + (if k = 7 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_0 (k : Fin 24) : Tt 0 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_7 (k : Fin 24) : Tt 7 k = (if k = 23 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_14 (k : Fin 24) : Tt 14 k = (if k = 16 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_23 (k : Fin 24) : Tt 23 k = (if k = 7 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_14 (k : Fin 24) : Tx 14 k = (if k = 9 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_16 (k : Fin 24) : Tx 16 k = (if k = 9 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_17 (k : Fin 24) : Tx 17 k = (if k = 18 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_23 (k : Fin 24) : Tx 23 k = (if k = 0 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_23 (k : Fin 24) : X 23 k = (if k = 14 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_14 (k : Fin 24) : Y 14 k = (if k = 8 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_23 (k : Fin 24) : Y 23 k = (if k = 17 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 23 k =
    (if k = 23 then (2 : ℝ) else 0) := by
  simp [C4, Matrix.mul_apply, base_L_8, base_L_17, base_L_18, base_T_0, base_T_7, base_T_23, base_Tt_0, base_Tt_7, base_Tt_14, base_Tt_23, base_Tx_14, base_Tx_16, base_Tx_17, base_Tx_23, base_X_23, base_Y_14, base_Y_23,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c2_row (k : Fin 24) : C2 23 k =
    (if k = 23 then (8 : ℝ) else 0) := by
  simp [C2, Matrix.mul_apply, base_L_8, base_L_17, base_L_18, base_T_0, base_T_7, base_T_23, base_Tt_0, base_Tt_7, base_Tt_14, base_Tt_23, base_Tx_14, base_Tx_16, base_Tx_17, base_Tx_23, base_X_23, base_Y_14, base_Y_23,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c1_row (k : Fin 24) : C1 23 k =
    0 := by
  simp [C1, Matrix.mul_apply, base_L_8, base_L_17, base_L_18, base_T_0, base_T_7, base_T_23, base_Tt_0, base_Tt_7, base_Tt_14, base_Tt_23, base_Tx_14, base_Tx_16, base_Tx_17, base_Tx_23, base_X_23, base_Y_14, base_Y_23,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c0_row (k : Fin 24) : C0 23 k =
    (if k = 23 then (16 : ℝ) else 0) := by
  simp [C0, Matrix.mul_apply, base_L_8, base_L_17, base_L_18, base_T_0, base_T_7, base_T_23, base_Tt_0, base_Tt_7, base_Tt_14, base_Tt_23, base_Tx_14, base_Tx_16, base_Tx_17, base_Tx_23, base_X_23, base_Y_14, base_Y_23,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem litN_row (h r : ℝ) (k : Fin 24) :
    ZPN209.litN h r 23 k =
      (if k = 23 then r ^ 4 * (2 : ℝ) + r ^ 2 * h ^ 2 * (8 : ℝ) + h ^ 4 * (16 : ℝ) else 0) := by
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c4_row, c2_row, c1_row, c0_row]
  rcases eq_or_ne k 23 with rfl | h23
  · simp
    all_goals (try ring)
  · simp [h23]

noncomputable def rr (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 23 then (p h)⁻¹ * ((11 : ℝ) + (2 : ℝ) * (a h) + (1 : ℝ) * (a h) ^ 2) + (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * (2 : ℝ) + (s h) ^ 2 * h ^ 2 * (8 : ℝ) + h ^ 4 * (16 : ℝ)) + 1 / (4 * h ^ 2) + (6 : ℝ) + -(h ^ 2 / p h * ((11 : ℝ))) else 0) +
  (if k = 7 then (p h)⁻¹ * ((2 : ℝ) + (2 : ℝ) * (a h)) + -(h ^ 2 / p h * ((2 : ℝ))) else 0)

noncomputable def ri (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 8 then (p h)⁻¹ * ((6 : ℝ)) + (2 : ℝ) + -(h ^ 2 / p h * ((6 : ℝ))) else 0) +
  (if k = 22 then (p h)⁻¹ * ((-6 : ℝ) + (-6 : ℝ) * (a h)) + (-2 : ℝ) + -(h ^ 2 / p h * ((-6 : ℝ))) else 0)

theorem resid_row23 (h : ℝ) (k : Fin 24) :
    resid h 23 k = ((rr h k : ℝ) : ℂ) + ((ri h k : ℝ) : ℂ) * Complex.I := by
  simp only [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_row23, Mn3_row23, Mn3sq_row23, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, rr, ri]
  rcases eq_or_ne k 23 with rfl | h23
  · simp
    all_goals (try push_cast)
    all_goals (try ring)
  rcases eq_or_ne k 7 with rfl | h7
  · simp
    all_goals (try push_cast)
    all_goals (try ring)
  rcases eq_or_ne k 8 with rfl | h8
  · simp
    all_goals (try push_cast)
    all_goals (try ring)
  rcases eq_or_ne k 22 with rfl | h22
  · simp
    all_goals (try push_cast)
    all_goals (try ring)
  · simp [h23, h7, h8, h22, Ne.symm h23]

theorem realify_LL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 23) (Fin.castAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row23]
  simp

theorem realify_LR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 23) (Fin.natAdd 24 k) = -ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row23]
  simp

theorem realify_RL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 23) (Fin.castAdd 24 k) = ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row23]
  simp

theorem realify_RR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 23) (Fin.natAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row23]
  simp

theorem clear_re_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 23 = B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((23 : Fin 24) = 7) by decide, if_false, zero_add, add_zero]
  try unfold a
  try rw [chart_p]
  try rw [chart_q]
  try rw [chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_re_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 7 = B557.pev [0, 0, -288, 0, -576, 0, 800, 0, 128, 0, 800, 0, -576, 0, -288, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((7 : Fin 24) = 23) by decide, if_false, zero_add, add_zero]
  try unfold a
  try rw [chart_p]
  try rw [chart_q]
  try rw [chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_im_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 8 = B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [ri, if_true, show ¬((8 : Fin 24) = 22) by decide, if_false, zero_add, add_zero]
  try unfold a
  try rw [chart_p]
  try rw [chart_q]
  try rw [chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_im_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 22 = B557.pev [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [ri, if_true, show ¬((22 : Fin 24) = 8) by decide, if_false, zero_add, add_zero]
  try unfold a
  try rw [chart_p]
  try rw [chart_q]
  try rw [chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_row_re (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      (if k = 23 then B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z else 0) +
      (if k = 7 then B557.pev [0, 0, -288, 0, -576, 0, 800, 0, 128, 0, 800, 0, -576, 0, -288, 0, 0] z else 0) := by
  rcases eq_or_ne k 23 with rfl | h23
  · rw [clear_re_23 z hz0 hz1]; simp
  rcases eq_or_ne k 7 with rfl | h7
  · rw [clear_re_7 z hz0 hz1]; simp
  simp [rr, h23, h7]

theorem clear_row_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * ri (2 * z / (1 + z ^ 2)) k =
      (if k = 8 then B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z else 0) +
      (if k = 22 then B557.pev [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] z else 0) := by
  rcases eq_or_ne k 8 with rfl | h8
  · rw [clear_im_8 z hz0 hz1]; simp
  rcases eq_or_ne k 22 with rfl | h22
  · rw [clear_im_22 z hz0 hz1]; simp
  simp [ri, h8, h22]

theorem qg23_0 : B557.pget B074.Q_n3g5 1 0 = [0, 0, -288, 0, -576, 0, 800, 0, 128, 0, 800, 0, -576, 0, -288, 0, 0] := by
  decide +kernel

theorem qg23_1 : B557.pget B074.Q_n3g5 1 1 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by
  decide +kernel

theorem qg23_2 : B557.pget B074.Q_n3g5 1 2 = [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] := by
  decide +kernel

theorem qg23_3 : B557.pget B074.Q_n3g5 1 3 = [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] := by
  decide +kernel

theorem qg47_0 : B557.pget B074.Q_n3g6 3 0 = [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] := by
  decide +kernel

theorem qg47_1 : B557.pget B074.Q_n3g6 3 1 = [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] := by
  decide +kernel

theorem qg47_2 : B557.pget B074.Q_n3g6 3 2 = [0, 0, -288, 0, -576, 0, 800, 0, 128, 0, 800, 0, -576, 0, -288, 0, 0] := by
  decide +kernel

theorem qg47_3 : B557.pget B074.Q_n3g6 3 3 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by
  decide +kernel

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 23) (Fin.castAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_re z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg23_0, qg23_1, qg23_2, qg23_3] <;> ring

theorem quad_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 23) (Fin.natAdd 24 k) = -(lam z * ri (2 * z / (1 + z ^ 2)) k) := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg23_0, qg23_1, qg23_2, qg23_3] <;> ring

theorem quad_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 23) (Fin.castAdd 24 k) = lam z * ri (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg47_0, qg47_1, qg47_2, qg47_3] <;> ring

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 23) (Fin.natAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_re z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg47_0, qg47_1, qg47_2, qg47_3] <;> ring

end R23


theorem literal_low074_mode_3_row_23
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 23 ∨ i.val = 47) :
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
  · obtain rfl : i = Fin.castAdd 24 (23 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R23.realify_LL]; exact R23.quad_LL z hz0 hz1 k
    | right k => rw [R23.realify_LR, mul_neg]; exact R23.quad_LR z hz0 hz1 k
  · obtain rfl : i = Fin.natAdd 24 (23 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R23.realify_RL]; exact R23.quad_RL z hz0 hz1 k
    | right k => rw [R23.realify_RR]; exact R23.quad_RR z hz0 hz1 k


end CPhysLow074Mode3Rows22_23Clearing240
