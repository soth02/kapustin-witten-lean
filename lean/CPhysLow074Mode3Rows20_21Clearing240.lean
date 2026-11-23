import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows20_21Clearing240

theorem slotA_21 : slot (21 : Fin 24) = 7 := rfl
theorem slotA_6 : slot (6 : Fin 24) = 2 := rfl
theorem slotA_20 : slot (20 : Fin 24) = 6 := rfl
theorem slotA_11 : slot (11 : Fin 24) = 3 := rfl
theorem slotA_19 : slot (19 : Fin 24) = 6 := rfl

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

theorem j_row_one (k : Fin 8) : KWCPhys363.j 1 k = 0 := by
  fin_cases k <;>
    norm_num [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7,
      Matrix.mul_apply, Fin.sum_univ_succ, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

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


namespace R21


theorem L_row_R (k : Fin 24) : L 21 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_P (k : Fin 24) : L 6 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem j_row_R (m : Fin 8) : KWCPhys363.j 7 m = if m = 2 then (-1 : ℝ) else 0 := by
  fin_cases m <;> first
    | (simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, Fin.ext_iff] <;> norm_num; done)
    | (simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num [Fin.ext_iff]; done)

theorem j_row_P (m : Fin 8) : KWCPhys363.j 2 m = if m = 7 then (1 : ℝ) else 0 := by
  fin_cases m <;> first
    | (simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, Fin.ext_iff] <;> norm_num; done)
    | (simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num [Fin.ext_iff]; done)

theorem G_row_R (k : Fin 24) : G 21 k = if k = 6 then (-1 : ℝ) else 0 := by
  simp only [G, kr, Matrix.add_apply, L_row_R, slotA_21, slotA_6, slotA_20, slotA_11, slotA_19, j_row_R, j_row_P]
  fin_cases k <;> norm_num [slot, fibre, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row_P (k : Fin 24) : G 6 k = if k = 21 then (1 : ℝ) else 0 := by
  simp only [G, kr, Matrix.add_apply, L_row_P, slotA_21, slotA_6, slotA_20, slotA_11, slotA_19, j_row_R, j_row_P]
  fin_cases k <;> norm_num [slot, fibre, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_col_R (k : Fin 24) : G k 21 = if k = 6 then (1 : ℝ) else 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.G_skew 21) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, G_row_R] at ht
  rw [ht]; split_ifs <;> norm_num

theorem L_col_R (k : Fin 24) : L k 21 = 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.L_skew 21) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, L_row_R] at ht
  rw [ht]; norm_num

theorem base_L_6 (k : Fin 24) : L 6 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_10 (k : Fin 24) : L 10 k = (if k = 11 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_15 (k : Fin 24) : L 15 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_20 (k : Fin 24) : L 20 k = (if k = 19 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_2 (k : Fin 24) : T 2 k = (if k = 4 then (1 : ℝ) else 0) + (if k = 21 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_4 (k : Fin 24) : T 4 k = (if k = 2 then (1 : ℝ) else 0) + (if k = 21 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_21 (k : Fin 24) : T 21 k = (if k = 2 then (-1 : ℝ) else 0) + (if k = 4 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_2 (k : Fin 24) : Tt 2 k = (if k = 4 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_4 (k : Fin 24) : Tt 4 k = (if k = 2 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_12 (k : Fin 24) : Tt 12 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_21 (k : Fin 24) : Tt 21 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_12 (k : Fin 24) : Tx 12 k = (if k = 11 then (-1 : ℝ) else 0) + (if k = 19 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_15 (k : Fin 24) : Tx 15 k = (if k = 10 then (1 : ℝ) else 0) + (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_21 (k : Fin 24) : Tx 21 k = (if k = 2 then (-1 : ℝ) else 0) + (if k = 4 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_21 (k : Fin 24) : X 21 k = (if k = 12 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_12 (k : Fin 24) : Y 12 k = (if k = 6 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_21 (k : Fin 24) : Y 21 k = (if k = 15 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 21 k = if k = 21 then 2 else 0 := by
  simp [C4, Matrix.mul_apply, base_L_6, base_L_10, base_L_15, base_L_20, base_T_2, base_T_4, base_T_21, base_Tt_2, base_Tt_4, base_Tt_12, base_Tt_21, base_Tx_12, base_Tx_15, base_Tx_21, base_X_21, base_Y_12, base_Y_21,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c2_row (k : Fin 24) : C2 21 k = if k = 21 then 0 else 0 := by
  simp [C2, Matrix.mul_apply, base_L_6, base_L_10, base_L_15, base_L_20, base_T_2, base_T_4, base_T_21, base_Tt_2, base_Tt_4, base_Tt_12, base_Tt_21, base_Tx_12, base_Tx_15, base_Tx_21, base_X_21, base_Y_12, base_Y_21,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c1_row (k : Fin 24) : C1 21 k =
    0 := by
  simp [C1, Matrix.mul_apply, base_L_6, base_L_10, base_L_15, base_L_20, base_T_2, base_T_4, base_T_21, base_Tt_2, base_Tt_4, base_Tt_12, base_Tt_21, base_Tx_12, base_Tx_15, base_Tx_21, base_X_21, base_Y_12, base_Y_21,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c0_row (k : Fin 24) : C0 21 k =
    0 := by
  simp [C0, Matrix.mul_apply, base_L_6, base_L_10, base_L_15, base_L_20, base_T_2, base_T_4, base_T_21, base_Tt_2, base_Tt_4, base_Tt_12, base_Tt_21, base_Tx_12, base_Tx_15, base_Tx_21, base_X_21, base_Y_12, base_Y_21,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem litN_row (h r : ℝ) (k : Fin 24) :
    ZPN209.litN h r 21 k =
      (r ^ 4 * 2 + r ^ 2 * h ^ 2 * 0 + h ^ 4 * 0) * (if k = 21 then (1 : ℝ) else 0) +
      (r * h ^ 3) * (0) +
      h ^ 4 * (0) := by
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    c4_row, c2_row, c1_row, c0_row]
  split_ifs <;> ring

theorem mode3_rowR (v : ℝ) (k : Fin 24) : mode3 v 21 k =
    (if k = 21 then Complex.I * 3 else 0) + (if k = 6 then (((-1) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 21 with rfl | h1
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R]
  rcases eq_or_ne k 6 with rfl | h2
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R]; try ring
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem mode3_rowP (v : ℝ) (k : Fin 24) : mode3 v 6 k =
    (if k = 6 then Complex.I * 3 else 0) + (if k = 21 then ((1 : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 6 with rfl | h1
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P]
  rcases eq_or_ne k 21 with rfl | h2
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P]; try ring
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem mode3_colR (v : ℝ) (m : Fin 24) : mode3 v m 21 =
    (if m = 21 then Complex.I * 3 else 0) + (if m = 6 then ((1 : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne m 21 with rfl | h1
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R]
  rcases eq_or_ne m 6 with rfl | h2
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R]; try ring
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R, h1, h2,
      Matrix.one_apply]

theorem Mn3_rowR (k : Fin 24) : Mn3 21 k =
    (if k = 21 then (3 : ℂ) else 0) + (if k = 6 then Complex.I else 0) := by
  rcases eq_or_ne k 21 with rfl | h1
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_R]
  rcases eq_or_ne k 6 with rfl | h2
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_R]
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_R, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem Mn3_rowP (k : Fin 24) : Mn3 6 k =
    (if k = 6 then (3 : ℂ) else 0) + (if k = 21 then -Complex.I else 0) := by
  rcases eq_or_ne k 6 with rfl | h1
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_P]
  rcases eq_or_ne k 21 with rfl | h2
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_P]
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row_P, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem gram_rowR (v : ℝ) (k : Fin 24) :
    ((mode3 v).conjTranspose * mode3 v) 21 k =
      (if k = 21 then ((9 + 1 ^ 2 : ℝ) : ℂ) else 0) +
      (if k = 6 then ((6 * 1 : ℝ) : ℂ) * Complex.I else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (21 : Fin 24) (6 : Fin 24) (by decide)]
  · simp only [Matrix.conjTranspose_apply, mode3_colR, mode3_rowR, mode3_rowP]
    rcases eq_or_ne k 21 with rfl | h1
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    rcases eq_or_ne k 6 with rfl | h2
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    · simp [h1, h2]
  · intro m hm
    simp [Matrix.conjTranspose_apply, mode3_colR, hm.1, hm.2]

theorem Mn3sq_rowR (k : Fin 24) : (Mn3 * Mn3) 21 k =
    (if k = 21 then (10 : ℂ) else 0) + (if k = 6 then 6 * Complex.I else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (21 : Fin 24) (6 : Fin 24) (by decide)]
  · simp only [Mn3_rowR, Mn3_rowP]
    rcases eq_or_ne k 21 with rfl | h1
    · simp; apply Complex.ext <;> simp <;> ring
    rcases eq_or_ne k 6 with rfl | h2
    · simp; try ring
    · simp [h1, h2]
  · intro m hm
    simp [Mn3_rowR, hm.1, hm.2]

noncomputable def rr (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 21 then (p h)⁻¹ * (9 + 1 ^ 2) +
      (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * 2 + (s h) ^ 2 * h ^ 2 * 0 + h ^ 4 * 0) +
      1 / (4 * h ^ 2) + 6 - h ^ 2 / p h * 10 else 0) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h * h ^ 3) * (0) + h ^ 4 * (0))

noncomputable def ri (h : ℝ) (k : Fin 24) : ℝ :=
  if k = 6 then (p h)⁻¹ * (6 * 1) + 2 - h ^ 2 / p h * 6 else 0

theorem resid_rowR (h : ℝ) (k : Fin 24) :
    resid h 21 k = ((rr h k : ℝ) : ℂ) + ((ri h k : ℝ) : ℂ) * Complex.I := by
  simp only [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_rowR, Mn3_rowR, Mn3sq_rowR, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, rr, ri]
  rcases eq_or_ne k 21 with rfl | h1
  · simp
    all_goals (try push_cast)
    all_goals (try ring)
  rcases eq_or_ne k 6 with rfl | h2
  · simp
    all_goals (try push_cast)
    all_goals (try ring)
  · simp [h1, h2, Ne.symm h1]
    all_goals (split_ifs <;> push_cast <;> ring)

theorem realify_LL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 21) (Fin.castAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_LR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 21) (Fin.natAdd 24 k) = -ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 21) (Fin.castAdd 24 k) = ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 21) (Fin.natAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem clear_diag (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 21 = B557.pev [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, if_false]
  try unfold a
  try rw [chart_p]
  try rw [chart_s z hz0 hz1]
  try rw [chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 6 = B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [ri, if_true]
  try unfold a
  try rw [chart_p]
  try rw [chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_off (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (c : ℝ) (k : Fin 24) (hk1 : k ≠ 21)
    (hc : c = 0)
    (e : ℝ) (he : e = 0) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      lam z * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ *
        ((s (2 * z / (1 + z ^ 2)) * (2 * z / (1 + z ^ 2)) ^ 3) * c +
          (2 * z / (1 + z ^ 2)) ^ 4 * e) := by
  simp only [rr, hk1, if_false, zero_add, hc, he]
  ring

theorem clear_row (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      (if k = 21 then B557.pev [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] z else 0) := by
  rcases eq_or_ne k 21 with rfl | h21
  · rw [clear_diag z hz0 hz1]; simp
  simp [rr, h21]

theorem clear_row_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * ri (2 * z / (1 + z ^ 2)) k = (if k = 6 then B557.pev [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] z else 0) := by
  rcases eq_or_ne k 6 with rfl | h2
  · rw [clear_im z hz0 hz1]; simp
  simp [ri, h2]

theorem qg21_0 : B557.pget B074.Q_n3g7 0 0 = [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] := by
  decide +kernel

theorem qg21_1 : B557.pget B074.Q_n3g7 0 1 = [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] := by
  decide +kernel

theorem qg45_0 : B557.pget B074.Q_n3g4 1 0 = [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] := by
  decide +kernel

theorem qg45_1 : B557.pget B074.Q_n3g4 1 1 = [81, 0, 2076, 0, 11140, 0, 2020, 0, -30634, 0, 2020, 0, 11140, 0, 2076, 0, 81] := by
  decide +kernel

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 21) (Fin.castAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg21_0, qg21_1] <;> ring

theorem quad_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 21) (Fin.natAdd 24 k) = -(lam z * ri (2 * z / (1 + z ^ 2)) k) := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg21_0, qg21_1] <;> ring

theorem quad_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 21) (Fin.castAdd 24 k) = lam z * ri (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg45_0, qg45_1] <;> ring

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 21) (Fin.natAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg45_0, qg45_1] <;> ring

end R21


theorem literal_low074_mode_3_row_21
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 21 ∨ i.val = 45) :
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
  · obtain rfl : i = Fin.castAdd 24 (21 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R21.realify_LL]; exact R21.quad_LL z hz0 hz1 k
    | right k => rw [R21.realify_LR, mul_neg]; exact R21.quad_LR z hz0 hz1 k
  · obtain rfl : i = Fin.natAdd 24 (21 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R21.realify_RL]; exact R21.quad_RL z hz0 hz1 k
    | right k => rw [R21.realify_RR]; exact R21.quad_RR z hz0 hz1 k


namespace R20


theorem L_row20 (k : Fin 24) : L 20 k = (if k = 19 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row11 (k : Fin 24) : L 11 k = (if k = 10 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row19 (k : Fin 24) : L 19 k = (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem j_row3 (m : Fin 8) : KWCPhys363.j 3 m = (if m = 6 then (-1 : ℝ) else 0) := by
  fin_cases m <;> first
    | (simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, Fin.ext_iff] <;> norm_num; done)
    | (simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num [Fin.ext_iff]; done)

theorem j_row6 (m : Fin 8) : KWCPhys363.j 6 m = (if m = 3 then (1 : ℝ) else 0) := by
  fin_cases m <;> first
    | (simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, Fin.ext_iff] <;> norm_num; done)
    | (simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num [Fin.ext_iff]; done)

theorem G_row20 (k : Fin 24) : G 20 k = (if k = 11 then (1 : ℝ) else 0) + (if k = 19 then (1 : ℝ) else 0) := by
  simp only [G, kr, Matrix.add_apply, L_row20, slotA_21, slotA_6, slotA_20, slotA_11, slotA_19, j_row3, j_row6]
  fin_cases k <;> norm_num [slot, fibre, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row11 (k : Fin 24) : G 11 k = (if k = 10 then (1 : ℝ) else 0) + (if k = 20 then (-1 : ℝ) else 0) := by
  simp only [G, kr, Matrix.add_apply, L_row11, slotA_21, slotA_6, slotA_20, slotA_11, slotA_19, j_row3, j_row6]
  fin_cases k <;> norm_num [slot, fibre, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row19 (k : Fin 24) : G 19 k = (if k = 10 then (1 : ℝ) else 0) + (if k = 20 then (-1 : ℝ) else 0) := by
  simp only [G, kr, Matrix.add_apply, L_row19, slotA_21, slotA_6, slotA_20, slotA_11, slotA_19, j_row3, j_row6]
  fin_cases k <;> norm_num [slot, fibre, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_col20 (k : Fin 24) : G k 20 = (if k = 11 then (-1 : ℝ) else 0) + (if k = 19 then (-1 : ℝ) else 0) := by
  have ht := congrFun (congrFun KWCPhysFrame007.G_skew 20) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, G_row20] at ht
  rw [ht]; split_ifs <;> norm_num

theorem L_col20 (k : Fin 24) : L k 20 = (if k = 19 then (-1 : ℝ) else 0) := by
  have ht := congrFun (congrFun KWCPhysFrame007.L_skew 20) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, L_row20] at ht
  rw [ht]; split_ifs <;> norm_num

theorem mode3_row20 (v : ℝ) (k : Fin 24) : mode3 v 20 k =
    (if k = 20 then Complex.I * 3 else 0) + (if k = 11 then ((1 : ℝ) : ℂ) else 0) + (if k = 19 then (((1 : ℝ) + (1 : ℝ) * v : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 20 with rfl | h20
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row20, L_row20]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 11 with rfl | h11
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row20, L_row20]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 19 with rfl | h19
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row20, L_row20]
    all_goals (try push_cast); all_goals (try ring)
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row20, L_row20, h20, h11, h19, Ne.symm h20, Ne.symm h11, Ne.symm h19, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem mode3_row11 (v : ℝ) (k : Fin 24) : mode3 v 11 k =
    (if k = 11 then Complex.I * 3 else 0) + (if k = 10 then (((1 : ℝ) + (1 : ℝ) * v : ℝ) : ℂ) else 0) + (if k = 20 then ((-1 : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 11 with rfl | h11
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row11, L_row11]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 10 with rfl | h10
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row11, L_row11]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 20 with rfl | h20
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row11, L_row11]
    all_goals (try push_cast); all_goals (try ring)
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row11, L_row11, h11, h10, h20, Ne.symm h11, Ne.symm h10, Ne.symm h20, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem mode3_row19 (v : ℝ) (k : Fin 24) : mode3 v 19 k =
    (if k = 19 then Complex.I * 3 else 0) + (if k = 10 then ((1 : ℝ) : ℂ) else 0) + (if k = 20 then (((-1 : ℝ) + (-1 : ℝ) * v : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 19 with rfl | h19
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row19, L_row19]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 10 with rfl | h10
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row19, L_row19]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 20 with rfl | h20
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row19, L_row19]
    all_goals (try push_cast); all_goals (try ring)
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_row19, L_row19, h19, h10, h20, Ne.symm h19, Ne.symm h10, Ne.symm h20, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem mode3_col20 (v : ℝ) (k : Fin 24) : mode3 v k 20 =
    (if k = 20 then Complex.I * 3 else 0) + (if k = 11 then ((-1 : ℝ) : ℂ) else 0) + (if k = 19 then (((-1 : ℝ) + (-1 : ℝ) * v : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 20 with rfl | h20
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col20, L_col20]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 11 with rfl | h11
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col20, L_col20]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 19 with rfl | h19
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col20, L_col20]
    all_goals (try push_cast); all_goals (try ring)
  · simp [mode3, CPhysOutputHermitianSymmetries134.lift, G_col20, L_col20, h20, h11, h19, Ne.symm h20, Ne.symm h11, Ne.symm h19, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem Mn3_row20 (k : Fin 24) : Mn3 20 k =
    (if k = 20 then (3 : ℂ) else 0) + (if k = 11 then -Complex.I else 0) + (if k = 19 then -Complex.I else 0) := by
  rcases eq_or_ne k 20 with rfl | h20
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row20]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 11 with rfl | h11
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row20]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 19 with rfl | h19
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row20]
    all_goals (try push_cast); all_goals (try ring)
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row20, h20, h11, h19, Ne.symm h20, Ne.symm h11, Ne.symm h19, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem Mn3_row11 (k : Fin 24) : Mn3 11 k =
    (if k = 11 then (3 : ℂ) else 0) + (if k = 10 then -Complex.I else 0) + (if k = 20 then Complex.I else 0) := by
  rcases eq_or_ne k 11 with rfl | h11
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row11]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 10 with rfl | h10
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row11]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 20 with rfl | h20
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row11]
    all_goals (try push_cast); all_goals (try ring)
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row11, h11, h10, h20, Ne.symm h11, Ne.symm h10, Ne.symm h20, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem Mn3_row19 (k : Fin 24) : Mn3 19 k =
    (if k = 19 then (3 : ℂ) else 0) + (if k = 10 then -Complex.I else 0) + (if k = 20 then Complex.I else 0) := by
  rcases eq_or_ne k 19 with rfl | h19
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row19]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 10 with rfl | h10
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row19]
    all_goals (try push_cast); all_goals (try ring)
  rcases eq_or_ne k 20 with rfl | h20
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row19]
    all_goals (try push_cast); all_goals (try ring)
  · simp [Mn3, CPhysOutputHermitianSymmetries134.lift, G_row19, h19, h10, h20, Ne.symm h19, Ne.symm h10, Ne.symm h20, Matrix.one_apply]
    all_goals (try push_cast); all_goals (try ring)

theorem gram_row20 (v : ℝ) (k : Fin 24) :
    ((mode3 v).conjTranspose * mode3 v) 20 k =
      (if k = 20 then ((10 + (1 + v) ^ 2 : ℝ) : ℂ) else 0) +
      (if k = 10 then ((-2 * (1 + v) : ℝ) : ℂ) else 0) +
      (if k = 11 then -(6 * Complex.I) else 0) +
      (if k = 19 then ((-6 * (1 + v) : ℝ) : ℂ) * Complex.I else 0) := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({20, 11, 19} : Finset (Fin 24)))]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Matrix.conjTranspose_apply, mode3_col20, mode3_row20, mode3_row11, mode3_row19]
    rcases eq_or_ne k 20 with rfl | h20
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    rcases eq_or_ne k 10 with rfl | h10
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    rcases eq_or_ne k 11 with rfl | h11
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    rcases eq_or_ne k 19 with rfl | h19
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    · simp [h20, h10, h11, h19]
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [Matrix.conjTranspose_apply, mode3_col20, hm.1, hm.2.1, hm.2.2]

theorem Mn3sq_row20 (k : Fin 24) : (Mn3 * Mn3) 20 k =
    (if k = 20 then (11 : ℂ) else 0) + (if k = 10 then (-2 : ℂ) else 0) +
    (if k = 11 then -(6 * Complex.I) else 0) + (if k = 19 then -(6 * Complex.I) else 0) := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({20, 11, 19} : Finset (Fin 24)))]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Mn3_row20, Mn3_row11, Mn3_row19]
    rcases eq_or_ne k 20 with rfl | h20
    · simp; apply Complex.ext <;> simp <;> ring
    rcases eq_or_ne k 10 with rfl | h10
    · simp; apply Complex.ext <;> simp <;> ring
    rcases eq_or_ne k 11 with rfl | h11
    · simp; apply Complex.ext <;> simp <;> ring
    rcases eq_or_ne k 19 with rfl | h19
    · simp; apply Complex.ext <;> simp <;> ring
    · simp [h20, h10, h11, h19]
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [Mn3_row20, hm.1, hm.2.1, hm.2.2]

theorem base_L_2 (k : Fin 24) : L 2 k = (if k = 1 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_11 (k : Fin 24) : L 11 k = (if k = 10 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_21 (k : Fin 24) : L 21 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_10 (k : Fin 24) : T 10 k = (if k = 15 then (1 : ℝ) else 0) + (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_15 (k : Fin 24) : T 15 k = (if k = 10 then (1 : ℝ) else 0) + (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_T_20 (k : Fin 24) : T 20 k = (if k = 10 then (-1 : ℝ) else 0) + (if k = 15 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_5 (k : Fin 24) : Tt 5 k = (if k = 1 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_10 (k : Fin 24) : Tt 10 k = (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_15 (k : Fin 24) : Tt 15 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_20 (k : Fin 24) : Tt 20 k = (if k = 10 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_1 (k : Fin 24) : Tx 1 k = (if k = 6 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_2 (k : Fin 24) : Tx 2 k = (if k = 21 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_5 (k : Fin 24) : Tx 5 k = (if k = 6 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_20 (k : Fin 24) : Tx 20 k = (if k = 15 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_20 (k : Fin 24) : X 20 k = (if k = 5 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_5 (k : Fin 24) : Y 5 k = (if k = 11 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_20 (k : Fin 24) : Y 20 k = (if k = 2 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, vr_Nx_0, vs_Nx_0, vr_Nx_1, vs_Nx_1, vr_Nx_2, vs_Nx_2, vr_Nx_3, vs_Nx_3, vr_Nx_4, vs_Nx_4, vr_Nx_5, vs_Nx_5, vr_Nx_6, vs_Nx_6, vr_Nx_7, vs_Nx_7, vr_Nw_0, vs_Nw_0, vr_Nw_1, vs_Nw_1, vr_Nw_2, vs_Nw_2, vr_Nw_3, vs_Nw_3, vr_Nw_4, vs_Nw_4, vr_Nw_5, vs_Nw_5, vr_Nw_6, vs_Nw_6, vr_Nw_7, vs_Nw_7, vr_Kmat0_0, vs_Kmat0_0, vr_Kmat0_1, vs_Kmat0_1, vr_Kmat0_2, vs_Kmat0_2, vr_Kmat0_3, vs_Kmat0_3, vr_Kmat0_4, vs_Kmat0_4, vr_Kmat0_5, vs_Kmat0_5, vr_Kmat0_6, vs_Kmat0_6, vr_Kmat0_7, vs_Kmat0_7, vr_Kmat1_0, vs_Kmat1_0, vr_Kmat1_1, vs_Kmat1_1, vr_Kmat1_2, vs_Kmat1_2, vr_Kmat1_3, vs_Kmat1_3, vr_Kmat1_4, vs_Kmat1_4, vr_Kmat1_5, vs_Kmat1_5, vr_Kmat1_6, vs_Kmat1_6, vr_Kmat1_7, vs_Kmat1_7, vr_Kmat2_0, vs_Kmat2_0, vr_Kmat2_1, vs_Kmat2_1, vr_Kmat2_2, vs_Kmat2_2, vr_Kmat2_3, vs_Kmat2_3, vr_Kmat2_4, vs_Kmat2_4, vr_Kmat2_5, vs_Kmat2_5, vr_Kmat2_6, vs_Kmat2_6, vr_Kmat2_7, vs_Kmat2_7, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 20 k =
    (if k = 10 then (-2 : ℝ) else 0) + (if k = 15 then (-2 : ℝ) else 0) + (if k = 20 then (2 : ℝ) else 0) := by
  simp [C4, Matrix.mul_apply, base_L_2, base_L_11, base_L_21, base_T_10, base_T_15, base_T_20, base_Tt_5, base_Tt_10, base_Tt_15, base_Tt_20, base_Tx_1, base_Tx_2, base_Tx_5, base_Tx_20, base_X_20, base_Y_5, base_Y_20,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c2_row (k : Fin 24) : C2 20 k =
    (if k = 15 then (-8 : ℝ) else 0) + (if k = 20 then (8 : ℝ) else 0) := by
  simp [C2, Matrix.mul_apply, base_L_2, base_L_11, base_L_21, base_T_10, base_T_15, base_T_20, base_Tt_5, base_Tt_10, base_Tt_15, base_Tt_20, base_Tx_1, base_Tx_2, base_Tx_5, base_Tx_20, base_X_20, base_Y_5, base_Y_20,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c1_row (k : Fin 24) : C1 20 k =
    (if k = 1 then (-(32 / 3 : ℝ)) else 0) := by
  simp [C1, Matrix.mul_apply, base_L_2, base_L_11, base_L_21, base_T_10, base_T_15, base_T_20, base_Tt_5, base_Tt_10, base_Tt_15, base_Tt_20, base_Tx_1, base_Tx_2, base_Tx_5, base_Tx_20, base_X_20, base_Y_5, base_Y_20,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c0_row (k : Fin 24) : C0 20 k =
    (if k = 10 then (-(32 / 3 : ℝ)) else 0) + (if k = 20 then (16 : ℝ) else 0) := by
  simp [C0, Matrix.mul_apply, base_L_2, base_L_11, base_L_21, base_T_10, base_T_15, base_T_20, base_Tt_5, base_Tt_10, base_Tt_15, base_Tt_20, base_Tx_1, base_Tx_2, base_Tx_5, base_Tx_20, base_X_20, base_Y_5, base_Y_20,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem litN_row (h r : ℝ) (k : Fin 24) :
    ZPN209.litN h r 20 k =
      (if k = 1 then r * h ^ 3 * (-(32 / 3 : ℝ)) else 0) +
      (if k = 10 then r ^ 4 * (-2 : ℝ) + h ^ 4 * (-(32 / 3 : ℝ)) else 0) +
      (if k = 15 then r ^ 4 * (-2 : ℝ) + r ^ 2 * h ^ 2 * (-8 : ℝ) else 0) +
      (if k = 20 then r ^ 4 * (2 : ℝ) + r ^ 2 * h ^ 2 * (8 : ℝ) + h ^ 4 * (16 : ℝ) else 0) := by
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c4_row, c2_row, c1_row, c0_row]
  rcases eq_or_ne k 1 with rfl | h1
  · simp
    all_goals (try ring)
  rcases eq_or_ne k 10 with rfl | h10
  · simp
    all_goals (try ring)
  rcases eq_or_ne k 15 with rfl | h15
  · simp
    all_goals (try ring)
  rcases eq_or_ne k 20 with rfl | h20
  · simp
    all_goals (try ring)
  · simp [h1, h10, h15, h20]

noncomputable def rr (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 20 then (p h)⁻¹ * (10 + (1 + a h) ^ 2) + (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * (2 : ℝ) + (s h) ^ 2 * h ^ 2 * (8 : ℝ) + h ^ 4 * (16 : ℝ)) + 1 / (4 * h ^ 2) + 6 - h ^ 2 / p h * 11 else 0) +
  (if k = 10 then (p h)⁻¹ * (-2 * (1 + a h)) + (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * (-2 : ℝ) + h ^ 4 * (-(32 / 3 : ℝ))) - h ^ 2 / p h * (-2) else 0) +
  (if k = 15 then (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * (-2 : ℝ) + (s h) ^ 2 * h ^ 2 * (-8 : ℝ)) else 0) +
  (if k = 1 then (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) * h ^ 3 * (-(32 / 3 : ℝ))) else 0)

noncomputable def ri (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 11 then (p h)⁻¹ * (-6) - 2 + h ^ 2 / p h * 6 else 0) +
  (if k = 19 then (p h)⁻¹ * (-6 * (1 + a h)) - 2 + h ^ 2 / p h * 6 else 0)

theorem resid_row20 (h : ℝ) (k : Fin 24) :
    resid h 20 k = ((rr h k : ℝ) : ℂ) + ((ri h k : ℝ) : ℂ) * Complex.I := by
  simp only [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_row20, Mn3_row20, Mn3sq_row20, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, rr, ri]
  rcases eq_or_ne k 20 with rfl | h20
  · simp
    all_goals (try push_cast)
    all_goals (try ring)
  rcases eq_or_ne k 10 with rfl | h10
  · simp
    all_goals (try push_cast)
    all_goals (try ring)
  rcases eq_or_ne k 15 with rfl | h15
  · simp
    all_goals (try push_cast)
    all_goals (try ring)
  rcases eq_or_ne k 1 with rfl | h1
  · simp
    all_goals (try push_cast)
    all_goals (try ring)
  rcases eq_or_ne k 11 with rfl | h11
  · simp
    all_goals (try push_cast)
    all_goals (try ring)
  rcases eq_or_ne k 19 with rfl | h19
  · simp
    all_goals (try push_cast)
    all_goals (try ring)
  · simp [h20, h10, h15, h1, h11, h19, Ne.symm h20]

theorem realify_LL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 20) (Fin.castAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row20]
  simp

theorem realify_LR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 20) (Fin.natAdd 24 k) = -ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row20]
  simp

theorem realify_RL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 20) (Fin.castAdd 24 k) = ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row20]
  simp

theorem realify_RR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 20) (Fin.natAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_row20]
  simp

theorem clear_re_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 20 = B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((20 : Fin 24) = 10) by decide, show ¬((20 : Fin 24) = 15) by decide, show ¬((20 : Fin 24) = 1) by decide, if_false, zero_add, add_zero]
  try unfold a
  try rw [chart_p]
  try rw [chart_q]
  try rw [chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_re_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 10 = B557.pev [-72, 0, 576, 0, -5856, 0, -1088, 0, 12880, 0, -1088, 0, -5856, 0, 576, 0, -72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((10 : Fin 24) = 20) by decide, show ¬((10 : Fin 24) = 15) by decide, show ¬((10 : Fin 24) = 1) by decide, if_false, zero_add, add_zero]
  try unfold a
  try rw [chart_p]
  try rw [chart_q]
  try rw [chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_re_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 15 = B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((15 : Fin 24) = 20) by decide, show ¬((15 : Fin 24) = 10) by decide, show ¬((15 : Fin 24) = 1) by decide, if_false, zero_add, add_zero]
  try unfold a
  try rw [chart_p]
  try rw [chart_q]
  try rw [chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_re_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 1 = B557.pev [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((1 : Fin 24) = 20) by decide, show ¬((1 : Fin 24) = 10) by decide, show ¬((1 : Fin 24) = 15) by decide, if_false, zero_add, add_zero]
  try unfold a
  try rw [chart_p]
  try rw [chart_q]
  try rw [chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_im_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 11 = B557.pev [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [ri, if_true, show ¬((11 : Fin 24) = 19) by decide, if_false, zero_add, add_zero]
  try unfold a
  try rw [chart_p]
  try rw [chart_q]
  try rw [chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_im_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 19 = B557.pev [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [ri, if_true, show ¬((19 : Fin 24) = 11) by decide, if_false, zero_add, add_zero]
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
      (if k = 20 then B557.pev [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] z else 0) +
      (if k = 10 then B557.pev [-72, 0, 576, 0, -5856, 0, -1088, 0, 12880, 0, -1088, 0, -5856, 0, 576, 0, -72] z else 0) +
      (if k = 15 then B557.pev [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] z else 0) +
      (if k = 1 then B557.pev [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] z else 0) := by
  rcases eq_or_ne k 20 with rfl | h20
  · rw [clear_re_20 z hz0 hz1]; simp
  rcases eq_or_ne k 10 with rfl | h10
  · rw [clear_re_10 z hz0 hz1]; simp
  rcases eq_or_ne k 15 with rfl | h15
  · rw [clear_re_15 z hz0 hz1]; simp
  rcases eq_or_ne k 1 with rfl | h1
  · rw [clear_re_1 z hz0 hz1]; simp
  simp [rr, h20, h10, h15, h1]

theorem clear_row_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * ri (2 * z / (1 + z ^ 2)) k =
      (if k = 11 then B557.pev [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] z else 0) +
      (if k = 19 then B557.pev [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] z else 0) := by
  rcases eq_or_ne k 11 with rfl | h11
  · rw [clear_im_11 z hz0 hz1]; simp
  rcases eq_or_ne k 19 with rfl | h19
  · rw [clear_im_19 z hz0 hz1]; simp
  simp [ri, h11, h19]

theorem qg20_0 : B557.pget B074.Q_n3g1 4 0 = [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] := by
  decide +kernel

theorem qg20_1 : B557.pget B074.Q_n3g1 4 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg20_2 : B557.pget B074.Q_n3g1 4 2 = [-72, 0, 576, 0, -5856, 0, -1088, 0, 12880, 0, -1088, 0, -5856, 0, 576, 0, -72] := by
  decide +kernel

theorem qg20_3 : B557.pget B074.Q_n3g1 4 3 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by
  decide +kernel

theorem qg20_4 : B557.pget B074.Q_n3g1 4 4 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by
  decide +kernel

theorem qg20_5 : B557.pget B074.Q_n3g1 4 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg20_6 : B557.pget B074.Q_n3g1 4 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg20_7 : B557.pget B074.Q_n3g1 4 7 = [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] := by
  decide +kernel

theorem qg20_8 : B557.pget B074.Q_n3g1 4 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg20_9 : B557.pget B074.Q_n3g1 4 9 = [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] := by
  decide +kernel

theorem qg44_0 : B557.pget B074.Q_n3g2 9 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg44_1 : B557.pget B074.Q_n3g2 9 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg44_2 : B557.pget B074.Q_n3g2 9 2 = [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] := by
  decide +kernel

theorem qg44_3 : B557.pget B074.Q_n3g2 9 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg44_4 : B557.pget B074.Q_n3g2 9 4 = [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] := by
  decide +kernel

theorem qg44_5 : B557.pget B074.Q_n3g2 9 5 = [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] := by
  decide +kernel

theorem qg44_6 : B557.pget B074.Q_n3g2 9 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg44_7 : B557.pget B074.Q_n3g2 9 7 = [-72, 0, 576, 0, -5856, 0, -1088, 0, 12880, 0, -1088, 0, -5856, 0, 576, 0, -72] := by
  decide +kernel

theorem qg44_8 : B557.pget B074.Q_n3g2 9 8 = [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] := by
  decide +kernel

theorem qg44_9 : B557.pget B074.Q_n3g2 9 9 = [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] := by
  decide +kernel

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 20) (Fin.castAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_re z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg20_0, qg20_1, qg20_2, qg20_3, qg20_4, qg20_5, qg20_6, qg20_7, qg20_8, qg20_9] <;> ring

theorem quad_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 20) (Fin.natAdd 24 k) = -(lam z * ri (2 * z / (1 + z ^ 2)) k) := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg20_0, qg20_1, qg20_2, qg20_3, qg20_4, qg20_5, qg20_6, qg20_7, qg20_8, qg20_9] <;> ring

theorem quad_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 20) (Fin.castAdd 24 k) = lam z * ri (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg44_0, qg44_1, qg44_2, qg44_3, qg44_4, qg44_5, qg44_6, qg44_7, qg44_8, qg44_9] <;> ring

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 20) (Fin.natAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_re z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg44_0, qg44_1, qg44_2, qg44_3, qg44_4, qg44_5, qg44_6, qg44_7, qg44_8, qg44_9] <;> ring

end R20


theorem literal_low074_mode_3_row_20
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 20 ∨ i.val = 44) :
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
  · obtain rfl : i = Fin.castAdd 24 (20 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R20.realify_LL]; exact R20.quad_LL z hz0 hz1 k
    | right k => rw [R20.realify_LR, mul_neg]; exact R20.quad_LR z hz0 hz1 k
  · obtain rfl : i = Fin.natAdd 24 (20 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R20.realify_RL]; exact R20.quad_RL z hz0 hz1 k
    | right k => rw [R20.realify_RR]; exact R20.quad_RR z hz0 hz1 k


end CPhysLow074Mode3Rows20_21Clearing240
