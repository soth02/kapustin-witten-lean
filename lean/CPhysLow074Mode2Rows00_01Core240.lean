import CPhysLow074Mode2Rows00_01Data240
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows00_01Row00Port240
theorem N_r0 (h r : ℝ) (j : Fin 24) :
    ZPN209.litN h r 0 j =
      (if j = 0 then 2 * r ^ 4 else 0) +
      (if j = 14 then -(16 / 3 : ℝ) * r * h ^ 3 else 0) +
      (if j = 16 then (16 / 3 : ℝ) * r * h ^ 3 else 0) := by
  have hn : ZPN209.litN h r = r ^ 4 • C4 + (r ^ 2 * h ^ 2) • C2 +
      (r * h ^ 3) • C1 + h ^ 4 • C0 :=
    CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r
  rw [hn]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    C4_r0, C2_r0, C1_r0, C0_r0]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

noncomputable def Fn (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (Complex.I * (2 : ℂ)) • 1 + CPhysOutputHermitianSymmetries134.lift (G + a h • L)
noncomputable def Mn : Matrix (Fin 24) (Fin 24) ℂ :=
  (2 : ℂ) • 1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G
noncomputable def E (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) • ((Fn h).conjTranspose * Fn h) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
    CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
  ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 +
  (2 : ℂ) • Mn - ((h ^ 2 / p h : ℝ) : ℂ) • (Mn * Mn)

theorem Fn_r0 (h : ℝ) (j : Fin 24) :
    Fn h 0 j = if j = 0 then Complex.I * 2 else 0 := by
  simp only [Fn, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply,
    Matrix.add_apply, Matrix.smul_apply, G_r0, L_r0,
    mul_zero, add_zero, Complex.ofRealHom_eq_coe, Complex.ofReal_zero,
    Matrix.one_apply]
  by_cases hj : j = 0
  · subst j; simp
  · simp [hj, Ne.symm hj]

theorem Fn_star (h : ℝ) : (Fn h).conjTranspose = -(Fn h) := by
  have hf : (G + a h • L).transpose = -(G + a h • L) :=
    CPhysOutputHermitianSymmetries134.F_skew h
  have hs : star (Complex.I * (2 : ℂ)) = -(Complex.I * (2 : ℂ)) :=
    CPhysOutputHermitianSymmetries134.mode_star (2 : ℤ)
  simp only [Fn, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hs,
    CPhysOutputHermitianSymmetries134.lift_conjTranspose, hf,
    CPhysOutputHermitianSymmetries134.lift_neg, neg_smul]
  rw [neg_add]

theorem Gram_r0 (h : ℝ) (j : Fin 24) :
    ((Fn h).conjTranspose * Fn h) 0 j = if j = 0 then 4 else 0 := by
  rw [Fn_star]
  simp only [Matrix.mul_apply, Matrix.neg_apply, Fn_r0, apply_ite,
    neg_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  split_ifs <;> simp_all [Fn_r0, Complex.I_mul_I, mul_assoc]
  all_goals norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem Mn_r0 (j : Fin 24) : Mn 0 j = if j = 0 then 2 else 0 := by
  simp only [Mn, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply,
    G_r0, Complex.ofRealHom_eq_coe, Complex.ofReal_zero, mul_zero,
    sub_zero, Matrix.one_apply]
  by_cases hj : j = 0
  · subst j; simp
  · simp [hj, Ne.symm hj]

theorem Mn_sq_r0 (j : Fin 24) : (Mn * Mn) 0 j = if j = 0 then 4 else 0 := by
  simp only [Matrix.mul_apply, Mn_r0, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  split_ifs <;> simp_all [Mn_r0]
  all_goals norm_num

theorem E_r0_value (h : ℝ) (j : Fin 24) : E h 0 j =
    (((if j = 0 then 4 * (p h)⁻¹ + 1 / (4 * h ^ 2) + 4 -
       (h ^ 2 / p h) * 4 else 0) +
       ZPN209.litN h (s h) 0 j / (h ^ 2 * (q h) ^ 2) : ℝ) : ℂ) := by
  simp only [E, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Gram_r0, Mn_r0, Mn_sq_r0,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply,
    Complex.ofRealHom_eq_coe]
  by_cases hj : j = 0
  · subst j
    simp only [if_true, Matrix.one_apply_eq]
    push_cast
    ring
  · simp only [if_neg hj, Matrix.one_apply_ne (Ne.symm hj),
      mul_zero, add_zero, zero_add, sub_zero]
    push_cast
    ring

theorem E_r0_im (h : ℝ) (j : Fin 24) : (E h 0 j).im = 0 := by
  rw [E_r0_value]
  rfl

theorem E_r0_re (h : ℝ) (hp : p h ≠ 0) (j : Fin 24) :
    (E h 0 j).re =
      (if j = 0 then 8 + 1 / (4 * h ^ 2) else 0) +
        ZPN209.litN h (s h) 0 j / (h ^ 2 * (q h) ^ 2) := by
  have hc : 4 * (p h)⁻¹ + 4 - (h ^ 2 / p h) * 4 = 8 := by
    field_simp [hp]
    simp only [p]
    ring
  rw [E_r0_value, Complex.ofReal_re]
  have hc' : 4 * (p h)⁻¹ + 1 / (4 * h ^ 2) + 4 - (h ^ 2 / p h) * 4 =
      8 + 1 / (4 * h ^ 2) := by linarith [hc]
  rw [hc']


noncomputable def H (z : ℝ) : ℝ := 2 * z / (1 + z ^ 2)
noncomputable def scale (z : ℝ) : ℝ :=
  16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2
noncomputable def Pdiag (z : ℝ) : ℝ :=
  72 * (1 - z ^ 2) ^ 6 * (1 + z ^ 2) ^ 2 +
  128 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 +
  (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 2
noncomputable def Poff (z : ℝ) : ℝ :=
  1536 * z ^ 3 * (1 - z ^ 2) ^ 3 * (1 + z ^ 2) ^ 2
noncomputable def Prow (z : ℝ) (j : Fin 24) : ℝ :=
  (if j = 0 then Pdiag z else 0) +
  (if j = 14 then -Poff z else 0) +
  (if j = 16 then Poff z else 0)

theorem chart_p (z : ℝ) : p (H z) = ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 := by
  have hd : 1 + z ^ 2 ≠ 0 := by positivity
  unfold p H
  field_simp
  ring
theorem chart_q (z : ℝ) : q (H z) =
    (3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2) := by
  have hd : 1 + z ^ 2 ≠ 0 := by positivity
  unfold q H
  field_simp
  ring
theorem chart_s (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    s (H z) = (1 - z ^ 2) / (1 + z ^ 2) := by
  have hb : 0 < 1 - z ^ 2 := by
    nlinarith [mul_pos hz0 (sub_pos.mpr hz1)]
  have hd : 0 < 1 + z ^ 2 := by positivity
  simp only [s, chart_p, Real.sqrt_sq_eq_abs, abs_of_pos (div_pos hb hd)]

theorem scaled_E_r0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (j : Fin 24) :
    scale z * (E (H z) 0 j).re = Prow z j := by
  have hb : 0 < 1 - z ^ 2 := by
    nlinarith [mul_pos hz0 (sub_pos.mpr hz1)]
  have hd : 0 < 1 + z ^ 2 := by positivity
  have hk : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4 := by positivity
  have hp : p (H z) ≠ 0 := by
    rw [chart_p]
    exact pow_ne_zero 2 (ne_of_gt (div_pos hb hd))
  rw [E_r0_re _ hp, N_r0, chart_s z hz0 hz1, chart_q]
  fin_cases j <;>
    norm_num [Prow, Pdiag, Poff, scale, H, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [ne_of_gt hz0, ne_of_gt hd, ne_of_gt hb, ne_of_gt hk] <;> ring

noncomputable def idx : Fin 8 → List ℕ :=
  ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43],
    [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40],
    [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]
noncomputable def tab : Fin 8 → B557.Raw3 :=
  ![B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3,
    B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7]
noncomputable def Q (z : ℝ) : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
  fun i j => ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
    B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z else 0
noncomputable def Er (h : ℝ) : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
  Fin.addCases
    (fun a => Fin.addCases (fun b => (E h a b).re) (fun b => -(E h a b).im) c)
    (fun a => Fin.addCases (fun b => (E h a b).im) (fun b => (E h a b).re) c) r



end CPhysLow074Mode2Rows00_01Row00Port240
