import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows02_03Clearing240

/-! Row 03: proof text ported verbatim from the accepted S74N2R03 source
(work/parallel-kw/mw43-s74n2r03239-628-98e302/src/CPhysLow074Mode2Row03Clearing238.lean, sha256 d79ff396...),
only its final theorem renamed to `row03_port`; it is not imported. -/
namespace R03

/-- Row 1 and column 1 of the literal 8×8 matrix `j` vanish. -/
theorem j_row1 (m : Fin 8) : KWCPhys363.j 1 m = 0 := by
  fin_cases m <;>
    simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight]

theorem j_col1 (m : Fin 8) : KWCPhys363.j m 1 = 0 := by
  fin_cases m <;>
    simp [KWCPhys363.j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight]

theorem adT_row0 (m : Fin 3) : adT 0 m = 0 := by
  fin_cases m <;> simp [adT]

theorem adT_col0 (m : Fin 3) : adT m 0 = 0 := by
  fin_cases m <;> simp [adT]

theorem slot3 : slot (3 : Fin 24) = 1 := rfl
theorem fibre3 : fibre (3 : Fin 24) = 0 := rfl

theorem G_row3 (k : Fin 24) : G 3 k = 0 := by
  simp [G, L, kr, slot3, fibre3, j_row1, adT_row0]

theorem G_col3 (k : Fin 24) : G k 3 = 0 := by
  simp [G, L, kr, slot3, fibre3, j_col1, adT_col0]

theorem L_row3 (k : Fin 24) : L 3 k = 0 := by
  simp [L, kr, slot3, fibre3, adT_row0]

theorem L_col3 (k : Fin 24) : L k 3 = 0 := by
  simp [L, kr, slot3, fibre3, adT_col0]


theorem E_row3 (h : ℝ) (b : Fin 24) :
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
    E 3 b = ((((p h)⁻¹ * 4 + 1 / (4 * h ^ 2) + 4 - h ^ 2 / p h * 4) *
        (1 : Matrix (Fin 24) (Fin 24) ℝ) 3 b +
      (h ^ 2 * (q h) ^ 2)⁻¹ * ZPN209.litN h (s h) 3 b : ℝ) : ℂ) := by
  intro Fn Mn E
  have hF3 : ∀ k : Fin 24, Fn k 3 = Complex.I * 2 * (1 : Matrix (Fin 24) (Fin 24) ℂ) k 3 := by
    intro k
    simp [Fn, CPhysOutputHermitianSymmetries134.lift, G_col3, L_col3]
  have hFr : Fn 3 b = Complex.I * 2 * (1 : Matrix (Fin 24) (Fin 24) ℂ) 3 b := by
    simp [Fn, CPhysOutputHermitianSymmetries134.lift, G_row3, L_row3]
  have hMr : ∀ k : Fin 24, Mn 3 k = 2 * (1 : Matrix (Fin 24) (Fin 24) ℂ) 3 k := by
    intro k
    simp [Mn, CPhysOutputHermitianSymmetries134.lift, G_row3]
  have h1 : (Fn.conjTranspose * Fn) 3 b = 4 * (1 : Matrix (Fin 24) (Fin 24) ℂ) 3 b := by
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, hF3]
    rw [Finset.sum_eq_single (3 : Fin 24)]
    · rw [hFr]
      simp only [Matrix.one_apply_eq, star_mul', mul_one]
      have : star Complex.I * Complex.I = 1 := by simp [Complex.ext_iff]
      have h2' : star (2 : ℂ) = 2 := by simp [Complex.ext_iff]
      rw [h2']
      linear_combination (4 * (1 : Matrix (Fin 24) (Fin 24) ℂ) 3 b) * this
    · intro k _ hk
      simp [Matrix.one_apply_ne hk]
    · simp
  have h2 : (Mn * Mn) 3 b = 4 * (1 : Matrix (Fin 24) (Fin 24) ℂ) 3 b := by
    rw [Matrix.mul_apply]
    simp only [hMr]
    rw [Finset.sum_eq_single (3 : Fin 24)]
    · rw [hMr]
      simp only [Matrix.one_apply_eq]
      ring
    · intro k _ hk
      simp [Matrix.one_apply_ne (Ne.symm hk)]
    · simp
  simp only [E, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h1, h2, hMr]
  simp only [CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  have hone : (1 : Matrix (Fin 24) (Fin 24) ℂ) 3 b = (((1 : Matrix (Fin 24) (Fin 24) ℝ) 3 b : ℝ) : ℂ) := by
    by_cases hb : (3 : Fin 24) = b
    · subst hb; simp
    · simp [Matrix.one_apply_ne hb]
  rw [hone]
  push_cast
  ring


theorem kr_row3 (B : Mat8) (D : Mat3) (b : Fin 24) : kr B D 3 b = B 1 (slot b) * D 0 (fibre b) := rfl

theorem slot_0 : slot (0 : Fin 24) = (0 : Fin 8) := rfl
theorem fibre_0 : fibre (0 : Fin 24) = (0 : Fin 3) := rfl
theorem slot_1 : slot (1 : Fin 24) = (0 : Fin 8) := rfl
theorem fibre_1 : fibre (1 : Fin 24) = (1 : Fin 3) := rfl
theorem slot_2 : slot (2 : Fin 24) = (0 : Fin 8) := rfl
theorem fibre_2 : fibre (2 : Fin 24) = (2 : Fin 3) := rfl
theorem slot_3 : slot (3 : Fin 24) = (1 : Fin 8) := rfl
theorem fibre_3 : fibre (3 : Fin 24) = (0 : Fin 3) := rfl
theorem slot_4 : slot (4 : Fin 24) = (1 : Fin 8) := rfl
theorem fibre_4 : fibre (4 : Fin 24) = (1 : Fin 3) := rfl
theorem slot_5 : slot (5 : Fin 24) = (1 : Fin 8) := rfl
theorem fibre_5 : fibre (5 : Fin 24) = (2 : Fin 3) := rfl
theorem slot_6 : slot (6 : Fin 24) = (2 : Fin 8) := rfl
theorem fibre_6 : fibre (6 : Fin 24) = (0 : Fin 3) := rfl
theorem slot_7 : slot (7 : Fin 24) = (2 : Fin 8) := rfl
theorem fibre_7 : fibre (7 : Fin 24) = (1 : Fin 3) := rfl
theorem slot_8 : slot (8 : Fin 24) = (2 : Fin 8) := rfl
theorem fibre_8 : fibre (8 : Fin 24) = (2 : Fin 3) := rfl
theorem slot_9 : slot (9 : Fin 24) = (3 : Fin 8) := rfl
theorem fibre_9 : fibre (9 : Fin 24) = (0 : Fin 3) := rfl
theorem slot_10 : slot (10 : Fin 24) = (3 : Fin 8) := rfl
theorem fibre_10 : fibre (10 : Fin 24) = (1 : Fin 3) := rfl
theorem slot_11 : slot (11 : Fin 24) = (3 : Fin 8) := rfl
theorem fibre_11 : fibre (11 : Fin 24) = (2 : Fin 3) := rfl
theorem slot_12 : slot (12 : Fin 24) = (4 : Fin 8) := rfl
theorem fibre_12 : fibre (12 : Fin 24) = (0 : Fin 3) := rfl
theorem slot_13 : slot (13 : Fin 24) = (4 : Fin 8) := rfl
theorem fibre_13 : fibre (13 : Fin 24) = (1 : Fin 3) := rfl
theorem slot_14 : slot (14 : Fin 24) = (4 : Fin 8) := rfl
theorem fibre_14 : fibre (14 : Fin 24) = (2 : Fin 3) := rfl
theorem slot_15 : slot (15 : Fin 24) = (5 : Fin 8) := rfl
theorem fibre_15 : fibre (15 : Fin 24) = (0 : Fin 3) := rfl
theorem slot_16 : slot (16 : Fin 24) = (5 : Fin 8) := rfl
theorem fibre_16 : fibre (16 : Fin 24) = (1 : Fin 3) := rfl
theorem slot_17 : slot (17 : Fin 24) = (5 : Fin 8) := rfl
theorem fibre_17 : fibre (17 : Fin 24) = (2 : Fin 3) := rfl
theorem slot_18 : slot (18 : Fin 24) = (6 : Fin 8) := rfl
theorem fibre_18 : fibre (18 : Fin 24) = (0 : Fin 3) := rfl
theorem slot_19 : slot (19 : Fin 24) = (6 : Fin 8) := rfl
theorem fibre_19 : fibre (19 : Fin 24) = (1 : Fin 3) := rfl
theorem slot_20 : slot (20 : Fin 24) = (6 : Fin 8) := rfl
theorem fibre_20 : fibre (20 : Fin 24) = (2 : Fin 3) := rfl
theorem slot_21 : slot (21 : Fin 24) = (7 : Fin 8) := rfl
theorem fibre_21 : fibre (21 : Fin 24) = (0 : Fin 3) := rfl
theorem slot_22 : slot (22 : Fin 24) = (7 : Fin 8) := rfl
theorem fibre_22 : fibre (22 : Fin 24) = (1 : Fin 3) := rfl
theorem slot_23 : slot (23 : Fin 24) = (7 : Fin 8) := rfl
theorem fibre_23 : fibre (23 : Fin 24) = (2 : Fin 3) := rfl

theorem sm_mul (r r' : Fin 8 → Fin 8) (u u' : Fin 8 → ℝ) :
    signedMatrix r u * signedMatrix r' u' =
      signedMatrix (fun i => r' (r i)) (fun i => u i * u' (r i)) := by
  ext i k
  simp only [Matrix.mul_apply, signedMatrix, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  split_ifs <;> simp

theorem C4_row3 (b : Fin 24) :
    ((kr Kmat0 adXf + kr Kmat1 adYf + kr Kmat2 adT) + (kr Kmat0 adXf + kr Kmat1 adYf + kr Kmat2 adT) * (kr Kmat0 adXf + kr Kmat1 adYf + kr Kmat2 adT)) 3 b = if b.val = 3 then 2 else 0 := by
  simp only [X, Y, L, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, KWCPhysFrame007.kr_mul, Matrix.mul_one, Matrix.one_mul,
    Kmat0, Kmat1, Kmat2, Nx, Nw, sm_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  simp only [kr_row3, signedMatrix]
  fin_cases b <;> simp [slot_0, fibre_0, slot_1, fibre_1, slot_2, fibre_2, slot_3, fibre_3, slot_4, fibre_4, slot_5, fibre_5, slot_6, fibre_6, slot_7, fibre_7, slot_8, fibre_8, slot_9, fibre_9, slot_10, fibre_10, slot_11, fibre_11, slot_12, fibre_12, slot_13, fibre_13, slot_14, fibre_14, slot_15, fibre_15, slot_16, fibre_16, slot_17, fibre_17, slot_18, fibre_18, slot_19, fibre_19, slot_20, fibre_20, slot_21, fibre_21, slot_22, fibre_22, slot_23, fibre_23, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem C2_row3 (b : Fin 24) :
    ((4 : ℝ) • (kr Kmat0 adXf + kr Kmat1 adYf) + (4 : ℝ) • ((kr Kmat0 adXf + kr Kmat1 adYf + kr Kmat2 adT) * kr Kmat2 adT + kr Kmat2 adT * (kr Kmat0 adXf + kr Kmat1 adYf + kr Kmat2 adT))) 3 b = 0 := by
  simp only [X, Y, L, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, KWCPhysFrame007.kr_mul, Matrix.mul_one, Matrix.one_mul,
    Kmat0, Kmat1, Kmat2, Nx, Nw, sm_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  simp only [kr_row3, signedMatrix]
  fin_cases b <;> simp [slot_0, fibre_0, slot_1, fibre_1, slot_2, fibre_2, slot_3, fibre_3, slot_4, fibre_4, slot_5, fibre_5, slot_6, fibre_6, slot_7, fibre_7, slot_8, fibre_8, slot_9, fibre_9, slot_10, fibre_10, slot_11, fibre_11, slot_12, fibre_12, slot_13, fibre_13, slot_14, fibre_14, slot_15, fibre_15, slot_16, fibre_16, slot_17, fibre_17, slot_18, fibre_18, slot_19, fibre_19, slot_20, fibre_20, slot_21, fibre_21, slot_22, fibre_22, slot_23, fibre_23, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem C1_row3 (b : Fin 24) :
    ((-(16 / 3 : ℝ)) • (Y * L) + (8 / 3 : ℝ) • (X * (kr Kmat0 adXf + kr Kmat1 adYf)) - (16 / 3 : ℝ) • (X * kr Kmat2 adT) + (8 / 3 : ℝ) • (Y * (L * (kr Kmat0 adXf + kr Kmat1 adYf) - (kr Kmat0 adXf + kr Kmat1 adYf) * L))) 3 b = if b.val = 13 ∨ b.val = 17 then 16 / 3 else 0 := by
  simp only [X, Y, L, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, KWCPhysFrame007.kr_mul, Matrix.mul_one, Matrix.one_mul,
    Kmat0, Kmat1, Kmat2, Nx, Nw, sm_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  simp only [kr_row3, signedMatrix]
  fin_cases b <;> simp [slot_0, fibre_0, slot_1, fibre_1, slot_2, fibre_2, slot_3, fibre_3, slot_4, fibre_4, slot_5, fibre_5, slot_6, fibre_6, slot_7, fibre_7, slot_8, fibre_8, slot_9, fibre_9, slot_10, fibre_10, slot_11, fibre_11, slot_12, fibre_12, slot_13, fibre_13, slot_14, fibre_14, slot_15, fibre_15, slot_16, fibre_16, slot_17, fibre_17, slot_18, fibre_18, slot_19, fibre_19, slot_20, fibre_20, slot_21, fibre_21, slot_22, fibre_22, slot_23, fibre_23, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem C0_row3 (b : Fin 24) :
    ((16 / 3 : ℝ) • kr Kmat2 adT - (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (kr Kmat2 adT * kr Kmat2 adT)) 3 b = 0 := by
  simp only [X, Y, L, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, KWCPhysFrame007.kr_mul, Matrix.mul_one, Matrix.one_mul,
    Kmat0, Kmat1, Kmat2, Nx, Nw, sm_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  simp only [kr_row3, signedMatrix]
  fin_cases b <;> simp [slot_0, fibre_0, slot_1, fibre_1, slot_2, fibre_2, slot_3, fibre_3, slot_4, fibre_4, slot_5, fibre_5, slot_6, fibre_6, slot_7, fibre_7, slot_8, fibre_8, slot_9, fibre_9, slot_10, fibre_10, slot_11, fibre_11, slot_12, fibre_12, slot_13, fibre_13, slot_14, fibre_14, slot_15, fibre_15, slot_16, fibre_16, slot_17, fibre_17, slot_18, fibre_18, slot_19, fibre_19, slot_20, fibre_20, slot_21, fibre_21, slot_22, fibre_22, slot_23, fibre_23, adT, adXf, adYf, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num


theorem litN_row3 (h r : ℝ) (b : Fin 24) :
    ZPN209.litN h r 3 b =
      r ^ 4 * (if b.val = 3 then 2 else 0) +
        r * h ^ 3 * (if b.val = 13 ∨ b.val = 17 then 16 / 3 else 0) := by
  have hN := CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r
  simp only at hN
  have e4 := C4_row3 b
  have e2 := C2_row3 b
  have e1 := C1_row3 b
  have e0 := C0_row3 b
  rw [hN]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e4 e2 e1 e0 ⊢
  linear_combination r ^ 4 * e4 + r ^ 2 * h ^ 2 * e2 + r * h ^ 3 * e1 + h ^ 4 * e0

/-- Real row values of E on the strict chart. -/
noncomputable def Rv (z : ℝ) (n : ℕ) : ℝ :=
  if n = 3 then
    (81 * z ^ 12 + 1086 * z ^ 10 + 7855 * z ^ 8 + 15748 * z ^ 6 + 7855 * z ^ 4 + 1086 * z ^ 2 + 81) /
      (16 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2)
  else if n = 13 ∨ n = 17 then
    96 * z * (1 - z ^ 2) * (1 + z ^ 2) ^ 2 / (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2
  else 0

theorem chart_row3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (b : Fin 24) :
    let h : ℝ := 2 * z / (1 + z ^ 2);
    (((p h)⁻¹ * 4 + 1 / (4 * h ^ 2) + 4 - h ^ 2 / p h * 4) *
        (1 : Matrix (Fin 24) (Fin 24) ℝ) 3 b +
      (h ^ 2 * (q h) ^ 2)⁻¹ * ZPN209.litN h (s h) 3 b) = Rv z b.val := by
  intro h
  have hz2 : 0 < 1 + z ^ 2 := by positivity
  have hk : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4 := by positivity
  have hw : 0 < 1 - z ^ 2 := by nlinarith
  have hp : p h = ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 := by
    simp only [p, h]; field_simp; ring
  have hs : s h = (1 - z ^ 2) / (1 + z ^ 2) := by
    rw [s, hp, Real.sqrt_sq (div_nonneg hw.le hz2.le)]
  have hq : q h = (3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2) := by
    simp only [q, h]; field_simp; ring
  have hhv : h = 2 * z / (1 + z ^ 2) := rfl
  have hz' : z ≠ 0 := hz0.ne'
  have hw' : 1 - z ^ 2 ≠ 0 := hw.ne'
  have hz2' : 1 + z ^ 2 ≠ 0 := hz2.ne'
  have hk' : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := hk.ne'
  rw [litN_row3, hs, hp, hq, hhv]
  by_cases h3 : b.val = 3
  · have hb : b = 3 := Fin.ext h3
    have h13 : ¬ (b.val = 13 ∨ b.val = 17) := by omega
    simp only [Rv, if_pos h3, if_neg h13]
    rw [hb, Matrix.one_apply_eq]
    field_simp
    ring
  · have hne : (3 : Fin 24) ≠ b := fun e => h3 (by rw [← e]; rfl)
    rw [Matrix.one_apply_ne hne]
    by_cases h13 : b.val = 13 ∨ b.val = 17
    · simp only [Rv, h3, h13, if_false, if_true]
      field_simp
      ring
    · simp only [Rv, h3, h13, if_false]
      ring

theorem pget_r3_0 : B557.pget B074.Q_n2g3 0 0 = ([81, 0, 924, 0, 5764, 0, 1124, 0, -15786, 0, 1124, 0, 5764, 0, 924, 0, 81] : List ℤ) := by decide

theorem pget_r3_1 : B557.pget B074.Q_n2g3 0 1 = ([0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] : List ℤ) := by decide

theorem pget_r3_2 : B557.pget B074.Q_n2g3 0 2 = ([0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] : List ℤ) := by decide

theorem pget_r3_3 : B557.pget B074.Q_n2g3 0 3 = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ) := by decide

theorem pget_r3_4 : B557.pget B074.Q_n2g3 0 4 = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ) := by decide

theorem pget_r3_5 : B557.pget B074.Q_n2g3 0 5 = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ) := by decide

theorem pget_r3_6 : B557.pget B074.Q_n2g3 0 6 = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ) := by decide

theorem pget_r3_7 : B557.pget B074.Q_n2g3 0 7 = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ) := by decide

theorem pget_r27_0 : B557.pget B074.Q_n2g0 4 0 = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ) := by decide

theorem pget_r27_1 : B557.pget B074.Q_n2g0 4 1 = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ) := by decide

theorem pget_r27_2 : B557.pget B074.Q_n2g0 4 2 = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ) := by decide

theorem pget_r27_3 : B557.pget B074.Q_n2g0 4 3 = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ) := by decide

theorem pget_r27_4 : B557.pget B074.Q_n2g0 4 4 = ([81, 0, 924, 0, 5764, 0, 1124, 0, -15786, 0, 1124, 0, 5764, 0, 924, 0, 81] : List ℤ) := by decide

theorem pget_r27_5 : B557.pget B074.Q_n2g0 4 5 = ([0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] : List ℤ) := by decide

theorem pget_r27_6 : B557.pget B074.Q_n2g0 4 6 = ([0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] : List ℤ) := by decide

theorem pget_r27_7 : B557.pget B074.Q_n2g0 4 7 = ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ) := by decide

theorem fv48_0 : ((0 : Fin 48) : ℕ) = 0 := rfl
theorem fv48_1 : ((1 : Fin 48) : ℕ) = 1 := rfl
theorem fv48_2 : ((2 : Fin 48) : ℕ) = 2 := rfl
theorem fv48_3 : ((3 : Fin 48) : ℕ) = 3 := rfl
theorem fv48_4 : ((4 : Fin 48) : ℕ) = 4 := rfl
theorem fv48_5 : ((5 : Fin 48) : ℕ) = 5 := rfl
theorem fv48_6 : ((6 : Fin 48) : ℕ) = 6 := rfl
theorem fv48_7 : ((7 : Fin 48) : ℕ) = 7 := rfl
theorem fv48_8 : ((8 : Fin 48) : ℕ) = 8 := rfl
theorem fv48_9 : ((9 : Fin 48) : ℕ) = 9 := rfl
theorem fv48_10 : ((10 : Fin 48) : ℕ) = 10 := rfl
theorem fv48_11 : ((11 : Fin 48) : ℕ) = 11 := rfl
theorem fv48_12 : ((12 : Fin 48) : ℕ) = 12 := rfl
theorem fv48_13 : ((13 : Fin 48) : ℕ) = 13 := rfl
theorem fv48_14 : ((14 : Fin 48) : ℕ) = 14 := rfl
theorem fv48_15 : ((15 : Fin 48) : ℕ) = 15 := rfl
theorem fv48_16 : ((16 : Fin 48) : ℕ) = 16 := rfl
theorem fv48_17 : ((17 : Fin 48) : ℕ) = 17 := rfl
theorem fv48_18 : ((18 : Fin 48) : ℕ) = 18 := rfl
theorem fv48_19 : ((19 : Fin 48) : ℕ) = 19 := rfl
theorem fv48_20 : ((20 : Fin 48) : ℕ) = 20 := rfl
theorem fv48_21 : ((21 : Fin 48) : ℕ) = 21 := rfl
theorem fv48_22 : ((22 : Fin 48) : ℕ) = 22 := rfl
theorem fv48_23 : ((23 : Fin 48) : ℕ) = 23 := rfl
theorem fv48_24 : ((24 : Fin 48) : ℕ) = 24 := rfl
theorem fv48_25 : ((25 : Fin 48) : ℕ) = 25 := rfl
theorem fv48_26 : ((26 : Fin 48) : ℕ) = 26 := rfl
theorem fv48_27 : ((27 : Fin 48) : ℕ) = 27 := rfl
theorem fv48_28 : ((28 : Fin 48) : ℕ) = 28 := rfl
theorem fv48_29 : ((29 : Fin 48) : ℕ) = 29 := rfl
theorem fv48_30 : ((30 : Fin 48) : ℕ) = 30 := rfl
theorem fv48_31 : ((31 : Fin 48) : ℕ) = 31 := rfl
theorem fv48_32 : ((32 : Fin 48) : ℕ) = 32 := rfl
theorem fv48_33 : ((33 : Fin 48) : ℕ) = 33 := rfl
theorem fv48_34 : ((34 : Fin 48) : ℕ) = 34 := rfl
theorem fv48_35 : ((35 : Fin 48) : ℕ) = 35 := rfl
theorem fv48_36 : ((36 : Fin 48) : ℕ) = 36 := rfl
theorem fv48_37 : ((37 : Fin 48) : ℕ) = 37 := rfl
theorem fv48_38 : ((38 : Fin 48) : ℕ) = 38 := rfl
theorem fv48_39 : ((39 : Fin 48) : ℕ) = 39 := rfl
theorem fv48_40 : ((40 : Fin 48) : ℕ) = 40 := rfl
theorem fv48_41 : ((41 : Fin 48) : ℕ) = 41 := rfl
theorem fv48_42 : ((42 : Fin 48) : ℕ) = 42 := rfl
theorem fv48_43 : ((43 : Fin 48) : ℕ) = 43 := rfl
theorem fv48_44 : ((44 : Fin 48) : ℕ) = 44 := rfl
theorem fv48_45 : ((45 : Fin 48) : ℕ) = 45 := rfl
theorem fv48_46 : ((46 : Fin 48) : ℕ) = 46 := rfl
theorem fv48_47 : ((47 : Fin 48) : ℕ) = 47 := rfl
theorem fv24_0 : ((0 : Fin 24) : ℕ) = 0 := rfl
theorem cv_0 : ((Fin.castAdd 24 (0 : Fin 24) : Fin (24 + 24)) : ℕ) = 0 := rfl
theorem nv_0 : ((Fin.natAdd 24 (0 : Fin 24) : Fin (24 + 24)) : ℕ) = 24 := rfl
theorem fv24_1 : ((1 : Fin 24) : ℕ) = 1 := rfl
theorem cv_1 : ((Fin.castAdd 24 (1 : Fin 24) : Fin (24 + 24)) : ℕ) = 1 := rfl
theorem nv_1 : ((Fin.natAdd 24 (1 : Fin 24) : Fin (24 + 24)) : ℕ) = 25 := rfl
theorem fv24_2 : ((2 : Fin 24) : ℕ) = 2 := rfl
theorem cv_2 : ((Fin.castAdd 24 (2 : Fin 24) : Fin (24 + 24)) : ℕ) = 2 := rfl
theorem nv_2 : ((Fin.natAdd 24 (2 : Fin 24) : Fin (24 + 24)) : ℕ) = 26 := rfl
theorem fv24_3 : ((3 : Fin 24) : ℕ) = 3 := rfl
theorem cv_3 : ((Fin.castAdd 24 (3 : Fin 24) : Fin (24 + 24)) : ℕ) = 3 := rfl
theorem nv_3 : ((Fin.natAdd 24 (3 : Fin 24) : Fin (24 + 24)) : ℕ) = 27 := rfl
theorem fv24_4 : ((4 : Fin 24) : ℕ) = 4 := rfl
theorem cv_4 : ((Fin.castAdd 24 (4 : Fin 24) : Fin (24 + 24)) : ℕ) = 4 := rfl
theorem nv_4 : ((Fin.natAdd 24 (4 : Fin 24) : Fin (24 + 24)) : ℕ) = 28 := rfl
theorem fv24_5 : ((5 : Fin 24) : ℕ) = 5 := rfl
theorem cv_5 : ((Fin.castAdd 24 (5 : Fin 24) : Fin (24 + 24)) : ℕ) = 5 := rfl
theorem nv_5 : ((Fin.natAdd 24 (5 : Fin 24) : Fin (24 + 24)) : ℕ) = 29 := rfl
theorem fv24_6 : ((6 : Fin 24) : ℕ) = 6 := rfl
theorem cv_6 : ((Fin.castAdd 24 (6 : Fin 24) : Fin (24 + 24)) : ℕ) = 6 := rfl
theorem nv_6 : ((Fin.natAdd 24 (6 : Fin 24) : Fin (24 + 24)) : ℕ) = 30 := rfl
theorem fv24_7 : ((7 : Fin 24) : ℕ) = 7 := rfl
theorem cv_7 : ((Fin.castAdd 24 (7 : Fin 24) : Fin (24 + 24)) : ℕ) = 7 := rfl
theorem nv_7 : ((Fin.natAdd 24 (7 : Fin 24) : Fin (24 + 24)) : ℕ) = 31 := rfl
theorem fv24_8 : ((8 : Fin 24) : ℕ) = 8 := rfl
theorem cv_8 : ((Fin.castAdd 24 (8 : Fin 24) : Fin (24 + 24)) : ℕ) = 8 := rfl
theorem nv_8 : ((Fin.natAdd 24 (8 : Fin 24) : Fin (24 + 24)) : ℕ) = 32 := rfl
theorem fv24_9 : ((9 : Fin 24) : ℕ) = 9 := rfl
theorem cv_9 : ((Fin.castAdd 24 (9 : Fin 24) : Fin (24 + 24)) : ℕ) = 9 := rfl
theorem nv_9 : ((Fin.natAdd 24 (9 : Fin 24) : Fin (24 + 24)) : ℕ) = 33 := rfl
theorem fv24_10 : ((10 : Fin 24) : ℕ) = 10 := rfl
theorem cv_10 : ((Fin.castAdd 24 (10 : Fin 24) : Fin (24 + 24)) : ℕ) = 10 := rfl
theorem nv_10 : ((Fin.natAdd 24 (10 : Fin 24) : Fin (24 + 24)) : ℕ) = 34 := rfl
theorem fv24_11 : ((11 : Fin 24) : ℕ) = 11 := rfl
theorem cv_11 : ((Fin.castAdd 24 (11 : Fin 24) : Fin (24 + 24)) : ℕ) = 11 := rfl
theorem nv_11 : ((Fin.natAdd 24 (11 : Fin 24) : Fin (24 + 24)) : ℕ) = 35 := rfl
theorem fv24_12 : ((12 : Fin 24) : ℕ) = 12 := rfl
theorem cv_12 : ((Fin.castAdd 24 (12 : Fin 24) : Fin (24 + 24)) : ℕ) = 12 := rfl
theorem nv_12 : ((Fin.natAdd 24 (12 : Fin 24) : Fin (24 + 24)) : ℕ) = 36 := rfl
theorem fv24_13 : ((13 : Fin 24) : ℕ) = 13 := rfl
theorem cv_13 : ((Fin.castAdd 24 (13 : Fin 24) : Fin (24 + 24)) : ℕ) = 13 := rfl
theorem nv_13 : ((Fin.natAdd 24 (13 : Fin 24) : Fin (24 + 24)) : ℕ) = 37 := rfl
theorem fv24_14 : ((14 : Fin 24) : ℕ) = 14 := rfl
theorem cv_14 : ((Fin.castAdd 24 (14 : Fin 24) : Fin (24 + 24)) : ℕ) = 14 := rfl
theorem nv_14 : ((Fin.natAdd 24 (14 : Fin 24) : Fin (24 + 24)) : ℕ) = 38 := rfl
theorem fv24_15 : ((15 : Fin 24) : ℕ) = 15 := rfl
theorem cv_15 : ((Fin.castAdd 24 (15 : Fin 24) : Fin (24 + 24)) : ℕ) = 15 := rfl
theorem nv_15 : ((Fin.natAdd 24 (15 : Fin 24) : Fin (24 + 24)) : ℕ) = 39 := rfl
theorem fv24_16 : ((16 : Fin 24) : ℕ) = 16 := rfl
theorem cv_16 : ((Fin.castAdd 24 (16 : Fin 24) : Fin (24 + 24)) : ℕ) = 16 := rfl
theorem nv_16 : ((Fin.natAdd 24 (16 : Fin 24) : Fin (24 + 24)) : ℕ) = 40 := rfl
theorem fv24_17 : ((17 : Fin 24) : ℕ) = 17 := rfl
theorem cv_17 : ((Fin.castAdd 24 (17 : Fin 24) : Fin (24 + 24)) : ℕ) = 17 := rfl
theorem nv_17 : ((Fin.natAdd 24 (17 : Fin 24) : Fin (24 + 24)) : ℕ) = 41 := rfl
theorem fv24_18 : ((18 : Fin 24) : ℕ) = 18 := rfl
theorem cv_18 : ((Fin.castAdd 24 (18 : Fin 24) : Fin (24 + 24)) : ℕ) = 18 := rfl
theorem nv_18 : ((Fin.natAdd 24 (18 : Fin 24) : Fin (24 + 24)) : ℕ) = 42 := rfl
theorem fv24_19 : ((19 : Fin 24) : ℕ) = 19 := rfl
theorem cv_19 : ((Fin.castAdd 24 (19 : Fin 24) : Fin (24 + 24)) : ℕ) = 19 := rfl
theorem nv_19 : ((Fin.natAdd 24 (19 : Fin 24) : Fin (24 + 24)) : ℕ) = 43 := rfl
theorem fv24_20 : ((20 : Fin 24) : ℕ) = 20 := rfl
theorem cv_20 : ((Fin.castAdd 24 (20 : Fin 24) : Fin (24 + 24)) : ℕ) = 20 := rfl
theorem nv_20 : ((Fin.natAdd 24 (20 : Fin 24) : Fin (24 + 24)) : ℕ) = 44 := rfl
theorem fv24_21 : ((21 : Fin 24) : ℕ) = 21 := rfl
theorem cv_21 : ((Fin.castAdd 24 (21 : Fin 24) : Fin (24 + 24)) : ℕ) = 21 := rfl
theorem nv_21 : ((Fin.natAdd 24 (21 : Fin 24) : Fin (24 + 24)) : ℕ) = 45 := rfl
theorem fv24_22 : ((22 : Fin 24) : ℕ) = 22 := rfl
theorem cv_22 : ((Fin.castAdd 24 (22 : Fin 24) : Fin (24 + 24)) : ℕ) = 22 := rfl
theorem nv_22 : ((Fin.natAdd 24 (22 : Fin 24) : Fin (24 + 24)) : ℕ) = 46 := rfl
theorem fv24_23 : ((23 : Fin 24) : ℕ) = 23 := rfl
theorem cv_23 : ((Fin.castAdd 24 (23 : Fin 24) : Fin (24 + 24)) : ℕ) = 23 := rfl
theorem nv_23 : ((Fin.natAdd 24 (23 : Fin 24) : Fin (24 + 24)) : ℕ) = 47 := rfl

noncomputable def Qfun (z : ℝ) : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
  let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
  let tab : Fin 8 → B557.Raw3 := ![B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7];
  fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z
      else 0

set_option maxHeartbeats 800000 in
theorem Q_r3_left (z : ℝ) (hz0 : 0 < z) (b : Fin 24) :
    Qfun z (Fin.castAdd 24 (3 : Fin 24)) (Fin.castAdd 24 b) = (16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Rv z b.val := by
  have hz : z ≠ 0 := hz0.ne'
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  fin_cases b <;> simp [fv48_0, fv48_1, fv48_2, fv48_3, fv48_4, fv48_5, fv48_6, fv48_7, fv48_8, fv48_9, fv48_10, fv48_11, fv48_12, fv48_13, fv48_14, fv48_15, fv48_16, fv48_17, fv48_18, fv48_19, fv48_20, fv48_21, fv48_22, fv48_23, fv48_24, fv48_25, fv48_26, fv48_27, fv48_28, fv48_29, fv48_30, fv48_31, fv48_32, fv48_33, fv48_34, fv48_35, fv48_36, fv48_37, fv48_38, fv48_39, fv48_40, fv48_41, fv48_42, fv48_43, fv48_44, fv48_45, fv48_46, fv48_47, fv24_0, cv_0, nv_0, fv24_1, cv_1, nv_1, fv24_2, cv_2, nv_2, fv24_3, cv_3, nv_3, fv24_4, cv_4, nv_4, fv24_5, cv_5, nv_5, fv24_6, cv_6, nv_6, fv24_7, cv_7, nv_7, fv24_8, cv_8, nv_8, fv24_9, cv_9, nv_9, fv24_10, cv_10, nv_10, fv24_11, cv_11, nv_11, fv24_12, cv_12, nv_12, fv24_13, cv_13, nv_13, fv24_14, cv_14, nv_14, fv24_15, cv_15, nv_15, fv24_16, cv_16, nv_16, fv24_17, cv_17, nv_17, fv24_18, cv_18, nv_18, fv24_19, cv_19, nv_19, fv24_20, cv_20, nv_20, fv24_21, cv_21, nv_21, fv24_22, cv_22, nv_22, fv24_23, cv_23, nv_23, Qfun, Fin.sum_univ_eight, Rv, B557.pev, pget_r3_0, pget_r3_1, pget_r3_2, pget_r3_3, pget_r3_4, pget_r3_5, pget_r3_6, pget_r3_7] <;>
    field_simp <;> ring

set_option maxHeartbeats 800000 in
theorem Q_r3_right (z : ℝ) (hz0 : 0 < z) (b : Fin 24) :
    Qfun z (Fin.castAdd 24 (3 : Fin 24)) (Fin.natAdd 24 b) = 0 := by
  have hz : z ≠ 0 := hz0.ne'
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  fin_cases b <;> simp [fv48_0, fv48_1, fv48_2, fv48_3, fv48_4, fv48_5, fv48_6, fv48_7, fv48_8, fv48_9, fv48_10, fv48_11, fv48_12, fv48_13, fv48_14, fv48_15, fv48_16, fv48_17, fv48_18, fv48_19, fv48_20, fv48_21, fv48_22, fv48_23, fv48_24, fv48_25, fv48_26, fv48_27, fv48_28, fv48_29, fv48_30, fv48_31, fv48_32, fv48_33, fv48_34, fv48_35, fv48_36, fv48_37, fv48_38, fv48_39, fv48_40, fv48_41, fv48_42, fv48_43, fv48_44, fv48_45, fv48_46, fv48_47, fv24_0, cv_0, nv_0, fv24_1, cv_1, nv_1, fv24_2, cv_2, nv_2, fv24_3, cv_3, nv_3, fv24_4, cv_4, nv_4, fv24_5, cv_5, nv_5, fv24_6, cv_6, nv_6, fv24_7, cv_7, nv_7, fv24_8, cv_8, nv_8, fv24_9, cv_9, nv_9, fv24_10, cv_10, nv_10, fv24_11, cv_11, nv_11, fv24_12, cv_12, nv_12, fv24_13, cv_13, nv_13, fv24_14, cv_14, nv_14, fv24_15, cv_15, nv_15, fv24_16, cv_16, nv_16, fv24_17, cv_17, nv_17, fv24_18, cv_18, nv_18, fv24_19, cv_19, nv_19, fv24_20, cv_20, nv_20, fv24_21, cv_21, nv_21, fv24_22, cv_22, nv_22, fv24_23, cv_23, nv_23, Qfun, Fin.sum_univ_eight, B557.pev, pget_r3_0, pget_r3_1, pget_r3_2, pget_r3_3, pget_r3_4, pget_r3_5, pget_r3_6, pget_r3_7]

set_option maxHeartbeats 800000 in
theorem Q_r27_left (z : ℝ) (hz0 : 0 < z) (b : Fin 24) :
    Qfun z (Fin.natAdd 24 (3 : Fin 24)) (Fin.castAdd 24 b) = 0 := by
  have hz : z ≠ 0 := hz0.ne'
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  fin_cases b <;> simp [fv48_0, fv48_1, fv48_2, fv48_3, fv48_4, fv48_5, fv48_6, fv48_7, fv48_8, fv48_9, fv48_10, fv48_11, fv48_12, fv48_13, fv48_14, fv48_15, fv48_16, fv48_17, fv48_18, fv48_19, fv48_20, fv48_21, fv48_22, fv48_23, fv48_24, fv48_25, fv48_26, fv48_27, fv48_28, fv48_29, fv48_30, fv48_31, fv48_32, fv48_33, fv48_34, fv48_35, fv48_36, fv48_37, fv48_38, fv48_39, fv48_40, fv48_41, fv48_42, fv48_43, fv48_44, fv48_45, fv48_46, fv48_47, fv24_0, cv_0, nv_0, fv24_1, cv_1, nv_1, fv24_2, cv_2, nv_2, fv24_3, cv_3, nv_3, fv24_4, cv_4, nv_4, fv24_5, cv_5, nv_5, fv24_6, cv_6, nv_6, fv24_7, cv_7, nv_7, fv24_8, cv_8, nv_8, fv24_9, cv_9, nv_9, fv24_10, cv_10, nv_10, fv24_11, cv_11, nv_11, fv24_12, cv_12, nv_12, fv24_13, cv_13, nv_13, fv24_14, cv_14, nv_14, fv24_15, cv_15, nv_15, fv24_16, cv_16, nv_16, fv24_17, cv_17, nv_17, fv24_18, cv_18, nv_18, fv24_19, cv_19, nv_19, fv24_20, cv_20, nv_20, fv24_21, cv_21, nv_21, fv24_22, cv_22, nv_22, fv24_23, cv_23, nv_23, Qfun, Fin.sum_univ_eight, B557.pev, pget_r27_0, pget_r27_1, pget_r27_2, pget_r27_3, pget_r27_4, pget_r27_5, pget_r27_6, pget_r27_7]

set_option maxHeartbeats 800000 in
theorem Q_r27_right (z : ℝ) (hz0 : 0 < z) (b : Fin 24) :
    Qfun z (Fin.natAdd 24 (3 : Fin 24)) (Fin.natAdd 24 b) = (16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Rv z b.val := by
  have hz : z ≠ 0 := hz0.ne'
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  fin_cases b <;> simp [fv48_0, fv48_1, fv48_2, fv48_3, fv48_4, fv48_5, fv48_6, fv48_7, fv48_8, fv48_9, fv48_10, fv48_11, fv48_12, fv48_13, fv48_14, fv48_15, fv48_16, fv48_17, fv48_18, fv48_19, fv48_20, fv48_21, fv48_22, fv48_23, fv48_24, fv48_25, fv48_26, fv48_27, fv48_28, fv48_29, fv48_30, fv48_31, fv48_32, fv48_33, fv48_34, fv48_35, fv48_36, fv48_37, fv48_38, fv48_39, fv48_40, fv48_41, fv48_42, fv48_43, fv48_44, fv48_45, fv48_46, fv48_47, fv24_0, cv_0, nv_0, fv24_1, cv_1, nv_1, fv24_2, cv_2, nv_2, fv24_3, cv_3, nv_3, fv24_4, cv_4, nv_4, fv24_5, cv_5, nv_5, fv24_6, cv_6, nv_6, fv24_7, cv_7, nv_7, fv24_8, cv_8, nv_8, fv24_9, cv_9, nv_9, fv24_10, cv_10, nv_10, fv24_11, cv_11, nv_11, fv24_12, cv_12, nv_12, fv24_13, cv_13, nv_13, fv24_14, cv_14, nv_14, fv24_15, cv_15, nv_15, fv24_16, cv_16, nv_16, fv24_17, cv_17, nv_17, fv24_18, cv_18, nv_18, fv24_19, cv_19, nv_19, fv24_20, cv_20, nv_20, fv24_21, cv_21, nv_21, fv24_22, cv_22, nv_22, fv24_23, cv_23, nv_23, Qfun, Fin.sum_univ_eight, Rv, B557.pev, pget_r27_0, pget_r27_1, pget_r27_2, pget_r27_3, pget_r27_4, pget_r27_5, pget_r27_6, pget_r27_7] <;>
    field_simp <;> ring

theorem row03_port
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 3 ∨ i.val = 27) :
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
  have hE : ∀ b : Fin 24, E 3 b = (((((p h)⁻¹ * 4 + 1 / (4 * h ^ 2) + 4 - h ^ 2 / p h * 4) *
        (1 : Matrix (Fin 24) (Fin 24) ℝ) 3 b +
      (h ^ 2 * (q h) ^ 2)⁻¹ * ZPN209.litN h (s h) 3 b : ℝ)) : ℂ) := fun b => E_row3 h b
  have hR : ∀ b : Fin 24, (E 3 b).re = Rv z b.val := fun b => by
    rw [hE b, Complex.ofReal_re]; exact chart_row3 z hz0 hz1 b
  have hI : ∀ b : Fin 24, (E 3 b).im = 0 := fun b => by
    rw [hE b, Complex.ofReal_im]
  show Qfun z i j = _
  rcases hi with hi | hi
  · have hi' : i = Fin.castAdd 24 (3 : Fin 24) := Fin.ext (by rw [hi]; rfl)
    subst hi'
    cases j using Fin.addCases with
    | left b =>
      have hEr : Er (Fin.castAdd 24 3) (Fin.castAdd 24 b) = Rv z b.val := by
        simp only [Er, Fin.addCases_left]; exact hR b
      rw [hEr, Q_r3_left z hz0 b]
    | right b =>
      have hEr : Er (Fin.castAdd 24 3) (Fin.natAdd 24 b) = 0 := by
        simp only [Er, Fin.addCases_left, Fin.addCases_right]; rw [hI b]; simp
      rw [hEr, Q_r3_right z hz0 b, mul_zero]
  · have hi' : i = Fin.natAdd 24 (3 : Fin 24) := Fin.ext (by rw [hi]; rfl)
    subst hi'
    cases j using Fin.addCases with
    | left b =>
      have hEr : Er (Fin.natAdd 24 3) (Fin.castAdd 24 b) = 0 := by
        simp only [Er, Fin.addCases_left, Fin.addCases_right]; exact hI b
      rw [hEr, Q_r27_left z hz0 b, mul_zero]
    | right b =>
      have hEr : Er (Fin.natAdd 24 3) (Fin.natAdd 24 b) = Rv z b.val := by
        simp only [Er, Fin.addCases_right]; exact hR b
      rw [hEr, Q_r27_right z hz0 b]

end R03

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


namespace R02


theorem L_row_R (k : Fin 24) : L 2 k = if k = 1 then (1 : ℝ) else 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem L_row_P (k : Fin 24) : L 1 k = if k = 2 then (-1 : ℝ) else 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row_R (k : Fin 24) : G 2 k = if k = 1 then (1 : ℝ) else 0 := by
  have h0 : KWCPhys363.j (slot 2) (slot k) = 0 := j_row_zero _
  simp [G, kr, h0, L_row_R]

theorem G_row_P (k : Fin 24) : G 1 k = if k = 2 then (-1 : ℝ) else 0 := by
  have h0 : KWCPhys363.j (slot 1) (slot k) = 0 := j_row_zero _
  simp [G, kr, h0, L_row_P]

theorem G_col_R (k : Fin 24) : G k 2 = if k = 1 then (-1 : ℝ) else 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.G_skew 2) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, G_row_R] at ht
  rw [ht]; split_ifs <;> norm_num

theorem L_col_R (k : Fin 24) : L k 2 = if k = 1 then (-1 : ℝ) else 0 := by
  have ht := congrFun (congrFun KWCPhysFrame007.L_skew 2) k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, L_row_R] at ht
  rw [ht]; split_ifs <;> norm_num

theorem base_L_5 (k : Fin 24) : L 5 k = (if k = 4 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_15 (k : Fin 24) : L 15 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_L_20 (k : Fin 24) : L 20 k = (if k = 19 then (1 : ℝ) else 0) := by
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

theorem base_Tt_11 (k : Fin 24) : Tt 11 k = (if k = 19 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tt_21 (k : Fin 24) : Tt 21 k = 0 := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_2 (k : Fin 24) : Tx 2 k = (if k = 21 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_11 (k : Fin 24) : Tx 11 k = (if k = 12 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_19 (k : Fin 24) : Tx 19 k = (if k = 12 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Tx_20 (k : Fin 24) : Tx 20 k = (if k = 15 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_X_2 (k : Fin 24) : X 2 k = (if k = 11 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_2 (k : Fin 24) : Y 2 k = (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem base_Y_11 (k : Fin 24) : Y 11 k = (if k = 5 then (1 : ℝ) else 0) := by
  fin_cases k <;> norm_num [T, Tx, Tt, X, Y, L, kr, Nx, Nw, Kmat0, Kmat1, Kmat2, signedMatrix, slot, fibre, adXf, adYf, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem c4_row (k : Fin 24) : C4 2 k = if k = 2 then 2 else 0 := by
  simp [C4, Matrix.mul_apply, base_L_5, base_L_15, base_L_20, base_T_2, base_T_4, base_T_21, base_Tt_2, base_Tt_4, base_Tt_11, base_Tt_21, base_Tx_2, base_Tx_11, base_Tx_19, base_Tx_20, base_X_2, base_Y_2, base_Y_11,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c2_row (k : Fin 24) : C2 2 k = if k = 2 then 8 else 0 := by
  simp [C2, Matrix.mul_apply, base_L_5, base_L_15, base_L_20, base_T_2, base_T_4, base_T_21, base_Tt_2, base_Tt_4, base_Tt_11, base_Tt_21, base_Tx_2, base_Tx_11, base_Tx_19, base_Tx_20, base_X_2, base_Y_2, base_Y_11,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c1_row (k : Fin 24) : C1 2 k =
    (if k = 12 then (16 / 3 : ℝ) else 0) + (if k = 19 then (32 / 3 : ℝ) else 0) := by
  simp [C1, Matrix.mul_apply, base_L_5, base_L_15, base_L_20, base_T_2, base_T_4, base_T_21, base_Tt_2, base_Tt_4, base_Tt_11, base_Tt_21, base_Tx_2, base_Tx_11, base_Tx_19, base_Tx_20, base_X_2, base_Y_2, base_Y_11,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem c0_row (k : Fin 24) : C0 2 k =
    (if k = 2 then (16 : ℝ) else 0) + (if k = 4 then (32 / 3 : ℝ) else 0) := by
  simp [C0, Matrix.mul_apply, base_L_5, base_L_15, base_L_20, base_T_2, base_T_4, base_T_21, base_Tt_2, base_Tt_4, base_Tt_11, base_Tt_21, base_Tx_2, base_Tx_11, base_Tx_19, base_Tx_20, base_X_2, base_Y_2, base_Y_11,
    add_mul, ite_mul, Finset.sum_add_distrib] <;> (split_ifs <;> ring)

theorem litN_row (h r : ℝ) (k : Fin 24) :
    ZPN209.litN h r 2 k =
      (r ^ 4 * 2 + r ^ 2 * h ^ 2 * 8 + h ^ 4 * 16) * (if k = 2 then (1 : ℝ) else 0) +
      (r * h ^ 3) * ((if k = 12 then (16 / 3 : ℝ) else 0) + (if k = 19 then (32 / 3 : ℝ) else 0)) +
      h ^ 4 * ((if k = 4 then (32 / 3 : ℝ) else 0)) := by
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    c4_row, c2_row, c1_row, c0_row]
  split_ifs <;> ring

theorem mode2_rowR (v : ℝ) (k : Fin 24) : mode2 v 2 k =
    (if k = 2 then Complex.I * 2 else 0) + (if k = 1 then (((1 + v) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 2 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R]
  rcases eq_or_ne k 1 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R]; try ring
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_R, L_row_R, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem mode2_rowP (v : ℝ) (k : Fin 24) : mode2 v 1 k =
    (if k = 1 then Complex.I * 2 else 0) + (if k = 2 then (((-(1 + v)) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne k 1 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P]
  rcases eq_or_ne k 2 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P]; try ring
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_row_P, L_row_P, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem mode2_colR (v : ℝ) (m : Fin 24) : mode2 v m 2 =
    (if m = 2 then Complex.I * 2 else 0) + (if m = 1 then (((-(1 + v)) : ℝ) : ℂ) else 0) := by
  rcases eq_or_ne m 2 with rfl | h1
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R]
  rcases eq_or_ne m 1 with rfl | h2
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R]; try ring
  · simp [mode2, CPhysOutputHermitianSymmetries134.lift, G_col_R, L_col_R, h1, h2,
      Matrix.one_apply]

theorem Mn2_rowR (k : Fin 24) : Mn2 2 k =
    (if k = 2 then (2 : ℂ) else 0) + (if k = 1 then -Complex.I else 0) := by
  rcases eq_or_ne k 2 with rfl | h1
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_R]
  rcases eq_or_ne k 1 with rfl | h2
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_R]
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_R, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem Mn2_rowP (k : Fin 24) : Mn2 1 k =
    (if k = 1 then (2 : ℂ) else 0) + (if k = 2 then Complex.I else 0) := by
  rcases eq_or_ne k 1 with rfl | h1
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_P]
  rcases eq_or_ne k 2 with rfl | h2
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_P]
  · simp [Mn2, CPhysOutputHermitianSymmetries134.lift, G_row_P, h1, h2,
      Matrix.one_apply, Ne.symm h1]

theorem gram_rowR (v : ℝ) (k : Fin 24) :
    ((mode2 v).conjTranspose * mode2 v) 2 k =
      (if k = 2 then ((4 + (1 + v) ^ 2 : ℝ) : ℂ) else 0) +
      (if k = 1 then ((-4 * (1 + v) : ℝ) : ℂ) * Complex.I else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (2 : Fin 24) (1 : Fin 24) (by decide)]
  · simp only [Matrix.conjTranspose_apply, mode2_colR, mode2_rowR, mode2_rowP]
    rcases eq_or_ne k 2 with rfl | h1
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    rcases eq_or_ne k 1 with rfl | h2
    · simp; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
    · simp [h1, h2]
  · intro m hm
    simp [Matrix.conjTranspose_apply, mode2_colR, hm.1, hm.2]

theorem Mn2sq_rowR (k : Fin 24) : (Mn2 * Mn2) 2 k =
    (if k = 2 then (5 : ℂ) else 0) + (if k = 1 then -(4 * Complex.I) else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add (2 : Fin 24) (1 : Fin 24) (by decide)]
  · simp only [Mn2_rowR, Mn2_rowP]
    rcases eq_or_ne k 2 with rfl | h1
    · simp; apply Complex.ext <;> simp <;> ring
    rcases eq_or_ne k 1 with rfl | h2
    · simp; try ring
    · simp [h1, h2]
  · intro m hm
    simp [Mn2_rowR, hm.1, hm.2]

noncomputable def rr (h : ℝ) (k : Fin 24) : ℝ :=
  (if k = 2 then (p h)⁻¹ * (4 + (1 + a h) ^ 2) +
      (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h) ^ 4 * 2 + (s h) ^ 2 * h ^ 2 * 8 + h ^ 4 * 16) +
      1 / (4 * h ^ 2) + 4 - h ^ 2 / p h * 5 else 0) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * ((s h * h ^ 3) * ((if k = 12 then (16 / 3 : ℝ) else 0) + (if k = 19 then (32 / 3 : ℝ) else 0)) + h ^ 4 * ((if k = 4 then (32 / 3 : ℝ) else 0)))

noncomputable def ri (h : ℝ) (k : Fin 24) : ℝ :=
  if k = 1 then (p h)⁻¹ * (-4 * (1 + a h)) - 2 + h ^ 2 / p h * 4 else 0

theorem resid_rowR (h : ℝ) (k : Fin 24) :
    resid h 2 k = ((rr h k : ℝ) : ℂ) + ((ri h k : ℝ) : ℂ) * Complex.I := by
  simp only [resid, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_rowR, Mn2_rowR, Mn2sq_rowR, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, litN_row, Matrix.one_apply, rr, ri]
  rcases eq_or_ne k 2 with rfl | h1
  · simp; push_cast; ring
  rcases eq_or_ne k 1 with rfl | h2
  · simp; push_cast; ring
  · simp [h1, h2, Ne.symm h1]
    all_goals (split_ifs <;> push_cast <;> ring)

theorem realify_LL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 2) (Fin.castAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_LR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.castAdd 24 2) (Fin.natAdd 24 k) = -ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RL (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 2) (Fin.castAdd 24 k) = ri h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem realify_RR (h : ℝ) (k : Fin 24) :
    realify (resid h) (Fin.natAdd 24 2) (Fin.natAdd 24 k) = rr h k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  rw [resid_rowR]
  simp

theorem clear_diag (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 2 = B557.pev [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  simp only [rr, if_true, show ¬((2 : Fin 24) = 4) by decide, show ¬((2 : Fin 24) = 12) by decide, show ¬((2 : Fin 24) = 19) by decide, if_false]
  unfold a
  rw [chart_p, chart_s z hz0 hz1, chart_q]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * ri (2 * z / (1 + z ^ 2)) 1 = B557.pev [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] z := by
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

theorem clear_off (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (c : ℝ) (k : Fin 24) (hk1 : k ≠ 2)
    (hc : c = (if k = 12 then (16 / 3 : ℝ) else 0) + (if k = 19 then (32 / 3 : ℝ) else 0))
    (e : ℝ) (he : e = (if k = 4 then (32 / 3 : ℝ) else 0)) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      lam z * ((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ *
        ((s (2 * z / (1 + z ^ 2)) * (2 * z / (1 + z ^ 2)) ^ 3) * c +
          (2 * z / (1 + z ^ 2)) ^ 4 * e) := by
  simp only [rr, hk1, if_false, zero_add, hc, he]
  ring

theorem clear_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 4 = B557.pev [0, 0, 0, 0, 6144, 0, 0, 0, -12288, 0, 0, 0, 6144, 0, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 0 4 (by decide) (by simp) (32 / 3 : ℝ) (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 12 = B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 (16 / 3 : ℝ) 12 (by decide) (by simp) 0 (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    lam z * rr (2 * z / (1 + z ^ 2)) 19 = B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z := by
  have hd := ne_of_gt (chart_d_pos z)
  have hb := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk := ne_of_gt (chart_k_pos z)
  have hz := ne_of_gt hz0
  rw [clear_off z hz0 hz1 (32 / 3 : ℝ) 19 (by decide) (by simp) 0 (by simp)]
  rw [chart_q, chart_s z hz0 hz1]
  simp only [B557.pev]
  unfold lam
  field_simp
  ring

theorem clear_row (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * rr (2 * z / (1 + z ^ 2)) k =
      (if k = 2 then B557.pev [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] z else 0) +
      (if k = 4 then B557.pev [0, 0, 0, 0, 6144, 0, 0, 0, -12288, 0, 0, 0, 6144, 0, 0, 0, 0] z else 0) +
      (if k = 12 then B557.pev [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] z else 0) +
      (if k = 19 then B557.pev [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] z else 0) := by
  rcases eq_or_ne k 2 with rfl | h2
  · rw [clear_diag z hz0 hz1]; simp
  rcases eq_or_ne k 4 with rfl | h4
  · rw [clear_4 z hz0 hz1]; simp
  rcases eq_or_ne k 12 with rfl | h12
  · rw [clear_12 z hz0 hz1]; simp
  rcases eq_or_ne k 19 with rfl | h19
  · rw [clear_19 z hz0 hz1]; simp
  simp [rr, h2, h4, h12, h19]

theorem clear_row_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    lam z * ri (2 * z / (1 + z ^ 2)) k = (if k = 1 then B557.pev [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] z else 0) := by
  rcases eq_or_ne k 1 with rfl | h2
  · rw [clear_im z hz0 hz1]; simp
  simp [ri, h2]

theorem qg2_0 : B557.pget B074.Q_n2g2 0 0 = [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] := by
  decide +kernel

theorem qg2_1 : B557.pget B074.Q_n2g2 0 1 = [0, 0, 0, 0, 6144, 0, 0, 0, -12288, 0, 0, 0, 6144, 0, 0, 0, 0] := by
  decide +kernel

theorem qg2_2 : B557.pget B074.Q_n2g2 0 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg2_3 : B557.pget B074.Q_n2g2 0 3 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by
  decide +kernel

theorem qg2_4 : B557.pget B074.Q_n2g2 0 4 = [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] := by
  decide +kernel

theorem qg2_5 : B557.pget B074.Q_n2g2 0 5 = [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] := by
  decide +kernel

theorem qg2_6 : B557.pget B074.Q_n2g2 0 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg2_7 : B557.pget B074.Q_n2g2 0 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg2_8 : B557.pget B074.Q_n2g2 0 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg2_9 : B557.pget B074.Q_n2g2 0 9 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg26_0 : B557.pget B074.Q_n2g1 5 0 = [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] := by
  decide +kernel

theorem qg26_1 : B557.pget B074.Q_n2g1 5 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg26_2 : B557.pget B074.Q_n2g1 5 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg26_3 : B557.pget B074.Q_n2g1 5 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg26_4 : B557.pget B074.Q_n2g1 5 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg26_5 : B557.pget B074.Q_n2g1 5 5 = [81, 0, 2220, 0, 10276, 0, 84, 0, -25322, 0, 84, 0, 10276, 0, 2220, 0, 81] := by
  decide +kernel

theorem qg26_6 : B557.pget B074.Q_n2g1 5 6 = [0, 0, 0, 0, 6144, 0, 0, 0, -12288, 0, 0, 0, 6144, 0, 0, 0, 0] := by
  decide +kernel

theorem qg26_7 : B557.pget B074.Q_n2g1 5 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

theorem qg26_8 : B557.pget B074.Q_n2g1 5 8 = [0, 0, 0, 1536, 0, -1536, 0, -3072, 0, 3072, 0, 1536, 0, -1536, 0, 0, 0] := by
  decide +kernel

theorem qg26_9 : B557.pget B074.Q_n2g1 5 9 = [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] := by
  decide +kernel

theorem quad_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 2) (Fin.castAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg2_0, qg2_1, qg2_2, qg2_3, qg2_4, qg2_5, qg2_6, qg2_7, qg2_8, qg2_9] <;> ring

theorem quad_LR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.castAdd 24 2) (Fin.natAdd 24 k) = -(lam z * ri (2 * z / (1 + z ^ 2)) k) := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg2_0, qg2_1, qg2_2, qg2_3, qg2_4, qg2_5, qg2_6, qg2_7, qg2_8, qg2_9] <;> ring

theorem quad_RL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 2) (Fin.castAdd 24 k) = lam z * ri (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row_im z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg26_0, qg26_1, qg26_2, qg26_3, qg26_4, qg26_5, qg26_6, qg26_7, qg26_8, qg26_9] <;> ring

theorem quad_RR (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (k : Fin 24) :
    qmat z (Fin.natAdd 24 2) (Fin.natAdd 24 k) = lam z * rr (2 * z / (1 + z ^ 2)) k := by
  rw [clear_row z hz0 hz1]
  fin_cases k <;> simp [qmat, idxL, tabL, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Fin.coe_castAdd, Fin.coe_natAdd, qg26_0, qg26_1, qg26_2, qg26_3, qg26_4, qg26_5, qg26_6, qg26_7, qg26_8, qg26_9] <;> ring

end R02


theorem literal_low074_mode_2_row_02
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 2 ∨ i.val = 26) :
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
  · obtain rfl : i = Fin.castAdd 24 (2 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R02.realify_LL]; exact R02.quad_LL z hz0 hz1 k
    | right k => rw [R02.realify_LR, mul_neg]; exact R02.quad_LR z hz0 hz1 k
  · obtain rfl : i = Fin.natAdd 24 (2 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [R02.realify_RL]; exact R02.quad_RL z hz0 hz1 k
    | right k => rw [R02.realify_RR]; exact R02.quad_RR z hz0 hz1 k


theorem literal_low074_mode_2_row_03
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 3 ∨ i.val = 27) :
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
  exact R03.row03_port z hz0 hz1 i j hi


end CPhysLow074Mode2Rows02_03Clearing240
