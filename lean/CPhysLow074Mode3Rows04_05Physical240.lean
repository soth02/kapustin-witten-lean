import CPhysLow074Mode3Rows04_05Data240
import CPhysLow074Mode3Rows04_05Algebra240
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows04_05Clearing240
noncomputable def Fn (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (Complex.I * (3 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
  CPhysOutputHermitianSymmetries134.lift (G + a h • L)
noncomputable def Mn : Matrix (Fin 24) (Fin 24) ℂ :=
  (3 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
  Complex.I • CPhysOutputHermitianSymmetries134.lift G
noncomputable def E (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) • ((Fn h).conjTranspose * Fn h) +
  (((h ^ 2 * q h ^ 2)⁻¹ : ℝ) : ℂ) •
    CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
  ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 + (2 : ℂ) • Mn -
    ((h ^ 2 / p h : ℝ) : ℂ) • (Mn * Mn)
noncomputable def Er (z : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ := fun r c =>
  Fin.addCases
    (fun a => Fin.addCases (fun b => (E (hchart z) a b).re)
      (fun b => -(E (hchart z) a b).im) c)
    (fun a => Fin.addCases (fun b => (E (hchart z) a b).im)
      (fun b => (E (hchart z) a b).re) c) r
theorem Fn_skew (h : ℝ) : (Fn h).conjTranspose = -Fn h := by
  have hf : (G + a h • L).transpose = -(G + a h • L) :=
    CPhysOutputHermitianSymmetries134.F_skew h
  simp only [Fn, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, CPhysOutputHermitianSymmetries134.lift_conjTranspose,
    hf, CPhysOutputHermitianSymmetries134.lift_neg]
  simp [neg_add, neg_smul, add_comm]
theorem gram (h : ℝ) : (Fn h).conjTranspose * Fn h = -(Fn h * Fn h) := by
  rw [Fn_skew, neg_mul]
theorem sum24c (f : Fin 24 → ℂ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  simp [Fin.sum_univ_succ]
  ring

theorem Fn_row_4 (h : ℝ) (j : Fin 24) :
    Fn h 4 j = if j = 4 then Complex.I * 3 else
      if j = 5 then (-1 : ℂ) * ((1 + a h : ℝ) : ℂ) else 0 := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [Fn, CPhysOutputHermitianSymmetries134.lift, Matrix.one_apply,
      G_row_4, L_row_4, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] <;> ring
theorem Mn_row_4 (j : Fin 24) :
    Mn 4 j = if j = 4 then 3 else
      if j = 5 then (1 : ℂ) * Complex.I else 0 := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [Mn, CPhysOutputHermitianSymmetries134.lift, Matrix.one_apply,
      G_row_4, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]

theorem Fn_row_5 (h : ℝ) (j : Fin 24) :
    Fn h 5 j = if j = 5 then Complex.I * 3 else
      if j = 4 then (1 : ℂ) * ((1 + a h : ℝ) : ℂ) else 0 := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [Fn, CPhysOutputHermitianSymmetries134.lift, Matrix.one_apply,
      G_row_5, L_row_5, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] <;> ring
theorem Mn_row_5 (j : Fin 24) :
    Mn 5 j = if j = 5 then 3 else
      if j = 4 then (-1 : ℂ) * Complex.I else 0 := by
  fin_cases j <;> apply Complex.ext <;>
    norm_num [Mn, CPhysOutputHermitianSymmetries134.lift, Matrix.one_apply,
      G_row_5, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]

theorem Fn_mul_row_4 (h : ℝ) (B : Matrix (Fin 24) (Fin 24) ℂ) (j : Fin 24) :
    (Fn h * B) 4 j = Complex.I * 3 * B 4 j +
      (-1 : ℂ) * ((1 + a h : ℝ) : ℂ) * B 5 j := by
  rw [Matrix.mul_apply, sum24c]
  norm_num [Fn_row_4, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  <;> ring
theorem Mn_mul_row_4 (B : Matrix (Fin 24) (Fin 24) ℂ) (j : Fin 24) :
    (Mn * B) 4 j = 3 * B 4 j + (1 : ℂ) * Complex.I * B 5 j := by
  rw [Matrix.mul_apply, sum24c]
  norm_num [Mn_row_4, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem Fn_sq_row_4 (h : ℝ) (j : Fin 24) :
    (Fn h * Fn h) 4 j = if j = 4 then
      ((-(9 + (1 + a h) ^ 2) : ℝ) : ℂ) else
      if j = 5 then (-6 : ℂ) * ((1 + a h : ℝ) : ℂ) * Complex.I else 0 := by
  rw [Fn_mul_row_4]
  by_cases hi : j = 4
  · subst j
    apply Complex.ext <;>
      norm_num [Fn_row_4, Fn_row_5, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] <;>
      norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] <;> ring
  · by_cases hj : j = 5
    · subst j
      apply Complex.ext <;>
        norm_num [Fn_row_4, Fn_row_5, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] <;>
        norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] <;> ring
    · simp [Fn_row_4, Fn_row_5, hi, hj]
theorem Mn_sq_row_4 (j : Fin 24) :
    (Mn * Mn) 4 j = if j = 4 then 10 else
      if j = 5 then (6 : ℂ) * Complex.I else 0 := by
  rw [Mn_mul_row_4]
  by_cases hi : j = 4
  · subst j
    apply Complex.ext <;>
      norm_num [Mn_row_4, Mn_row_5, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  · by_cases hj : j = 5
    · subst j
      apply Complex.ext <;>
        norm_num [Mn_row_4, Mn_row_5, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
    · simp [Mn_row_4, Mn_row_5, hi, hj]

theorem Fn_mul_row_5 (h : ℝ) (B : Matrix (Fin 24) (Fin 24) ℂ) (j : Fin 24) :
    (Fn h * B) 5 j = Complex.I * 3 * B 5 j +
      (1 : ℂ) * ((1 + a h : ℝ) : ℂ) * B 4 j := by
  rw [Matrix.mul_apply, sum24c]
  norm_num [Fn_row_5, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  <;> ring
theorem Mn_mul_row_5 (B : Matrix (Fin 24) (Fin 24) ℂ) (j : Fin 24) :
    (Mn * B) 5 j = 3 * B 5 j + (-1 : ℂ) * Complex.I * B 4 j := by
  rw [Matrix.mul_apply, sum24c]
  norm_num [Mn_row_5, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem Fn_sq_row_5 (h : ℝ) (j : Fin 24) :
    (Fn h * Fn h) 5 j = if j = 5 then
      ((-(9 + (1 + a h) ^ 2) : ℝ) : ℂ) else
      if j = 4 then (6 : ℂ) * ((1 + a h : ℝ) : ℂ) * Complex.I else 0 := by
  rw [Fn_mul_row_5]
  by_cases hi : j = 5
  · subst j
    apply Complex.ext <;>
      norm_num [Fn_row_4, Fn_row_5, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] <;>
      norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] <;> ring
  · by_cases hj : j = 4
    · subst j
      apply Complex.ext <;>
        norm_num [Fn_row_4, Fn_row_5, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] <;>
        norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] <;> ring
    · simp [Fn_row_4, Fn_row_5, hi, hj]
theorem Mn_sq_row_5 (j : Fin 24) :
    (Mn * Mn) 5 j = if j = 5 then 10 else
      if j = 4 then (-6 : ℂ) * Complex.I else 0 := by
  rw [Mn_mul_row_5]
  by_cases hi : j = 5
  · subst j
    apply Complex.ext <;>
      norm_num [Mn_row_4, Mn_row_5, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  · by_cases hj : j = 4
    · subst j
      apply Complex.ext <;>
        norm_num [Mn_row_4, Mn_row_5, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
    · simp [Mn_row_4, Mn_row_5, hi, hj]

noncomputable def diagEntry (h : ℝ) : ℝ :=
  (9 + (1 + a h) ^ 2) / p h + 1 / (4 * h ^ 2) + 6 - 10 * h ^ 2 / p h +
  (2 * s h ^ 4 + 8 * s h ^ 2 * h ^ 2 + 16 * h ^ 4) / (h ^ 2 * q h ^ 2)
noncomputable def imagEntry (h : ℝ) : ℝ :=
  6 * (1 + a h) / p h + 2 - 6 * h ^ 2 / p h
noncomputable def c0Entry (h : ℝ) : ℝ :=
  (32 / 3 : ℝ) * h ^ 4 / (h ^ 2 * q h ^ 2)
noncomputable def c1Entry (h : ℝ) : ℝ :=
  (32 / 3 : ℝ) * s h * h ^ 3 / (h ^ 2 * q h ^ 2)

theorem E_re_entry_4_0 (h : ℝ) :
    (E h 4 0).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_1 (h : ℝ) :
    (E h 4 1).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_2 (h : ℝ) :
    (E h 4 2).re = c0Entry h := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_3 (h : ℝ) :
    (E h 4 3).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_4 (h : ℝ) :
    (E h 4 4).re = diagEntry h := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_5 (h : ℝ) :
    (E h 4 5).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_6 (h : ℝ) :
    (E h 4 6).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_7 (h : ℝ) :
    (E h 4 7).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_8 (h : ℝ) :
    (E h 4 8).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_9 (h : ℝ) :
    (E h 4 9).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_10 (h : ℝ) :
    (E h 4 10).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_11 (h : ℝ) :
    (E h 4 11).re = -c1Entry h := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_12 (h : ℝ) :
    (E h 4 12).re = -(c1Entry h / 2) := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_13 (h : ℝ) :
    (E h 4 13).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_14 (h : ℝ) :
    (E h 4 14).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_15 (h : ℝ) :
    (E h 4 15).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_16 (h : ℝ) :
    (E h 4 16).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_17 (h : ℝ) :
    (E h 4 17).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_18 (h : ℝ) :
    (E h 4 18).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_19 (h : ℝ) :
    (E h 4 19).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_20 (h : ℝ) :
    (E h 4 20).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_21 (h : ℝ) :
    (E h 4 21).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_22 (h : ℝ) :
    (E h 4 22).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_4_23 (h : ℝ) :
    (E h 4 23).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_row_4 (h : ℝ) (j : Fin 24) : (E h 4 j).re = if j = 2 then c0Entry h else (if j = 4 then diagEntry h else (if j = 11 then -c1Entry h else (if j = 12 then -(c1Entry h / 2) else (0)))) := by
  fin_cases j

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_0 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_1 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_2 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_3 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_4 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_5 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_6 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_7 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_8 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_9 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_10 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_11 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_12 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_13 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_14 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_15 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_16 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_17 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_18 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_19 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_20 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_21 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_22 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_4_23 h

theorem E_im_entry_4_0 (h : ℝ) :
    (E h 4 0).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_1 (h : ℝ) :
    (E h 4 1).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_2 (h : ℝ) :
    (E h 4 2).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_3 (h : ℝ) :
    (E h 4 3).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_4 (h : ℝ) :
    (E h 4 4).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_5 (h : ℝ) :
    (E h 4 5).im = (1 : ℝ) * imagEntry h := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_6 (h : ℝ) :
    (E h 4 6).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_7 (h : ℝ) :
    (E h 4 7).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_8 (h : ℝ) :
    (E h 4 8).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_9 (h : ℝ) :
    (E h 4 9).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_10 (h : ℝ) :
    (E h 4 10).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_11 (h : ℝ) :
    (E h 4 11).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_12 (h : ℝ) :
    (E h 4 12).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_13 (h : ℝ) :
    (E h 4 13).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_14 (h : ℝ) :
    (E h 4 14).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_15 (h : ℝ) :
    (E h 4 15).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_16 (h : ℝ) :
    (E h 4 16).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_17 (h : ℝ) :
    (E h 4 17).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_18 (h : ℝ) :
    (E h 4 18).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_19 (h : ℝ) :
    (E h 4 19).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_20 (h : ℝ) :
    (E h 4 20).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_21 (h : ℝ) :
    (E h 4 21).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_22 (h : ℝ) :
    (E h 4 22).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_4_23 (h : ℝ) :
    (E h 4 23).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_4, Mn_sq_row_4, Mn_row_4]
  norm_num only [C4_row_4, C2_row_4, C1_row_4, C0_row_4,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_row_4 (h : ℝ) (j : Fin 24) : (E h 4 j).im = if j = 5 then (1 : ℝ) * imagEntry h else 0 := by
  fin_cases j

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_0 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_1 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_2 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_3 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_4 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_5 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_6 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_7 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_8 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_9 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_10 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_11 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_12 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_13 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_14 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_15 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_16 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_17 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_18 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_19 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_20 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_21 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_22 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_4_23 h

theorem E_re_entry_5_0 (h : ℝ) :
    (E h 5 0).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_1 (h : ℝ) :
    (E h 5 1).re = -c0Entry h := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_2 (h : ℝ) :
    (E h 5 2).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_3 (h : ℝ) :
    (E h 5 3).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_4 (h : ℝ) :
    (E h 5 4).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_5 (h : ℝ) :
    (E h 5 5).re = diagEntry h := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_6 (h : ℝ) :
    (E h 5 6).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_7 (h : ℝ) :
    (E h 5 7).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_8 (h : ℝ) :
    (E h 5 8).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_9 (h : ℝ) :
    (E h 5 9).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_10 (h : ℝ) :
    (E h 5 10).re = c1Entry h := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_11 (h : ℝ) :
    (E h 5 11).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_12 (h : ℝ) :
    (E h 5 12).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_13 (h : ℝ) :
    (E h 5 13).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_14 (h : ℝ) :
    (E h 5 14).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_15 (h : ℝ) :
    (E h 5 15).re = -(c1Entry h / 2) := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_16 (h : ℝ) :
    (E h 5 16).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_17 (h : ℝ) :
    (E h 5 17).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_18 (h : ℝ) :
    (E h 5 18).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_19 (h : ℝ) :
    (E h 5 19).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_20 (h : ℝ) :
    (E h 5 20).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_21 (h : ℝ) :
    (E h 5 21).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_22 (h : ℝ) :
    (E h 5 22).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_entry_5_23 (h : ℝ) :
    (E h 5 23).re = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_re_row_5 (h : ℝ) (j : Fin 24) : (E h 5 j).re = if j = 1 then -c0Entry h else (if j = 5 then diagEntry h else (if j = 10 then c1Entry h else (if j = 15 then -(c1Entry h / 2) else (0)))) := by
  fin_cases j

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_0 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_1 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_2 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_3 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_4 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_5 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_6 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_7 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_8 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_9 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_10 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_11 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_12 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_13 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_14 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_15 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_16 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_17 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_18 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_19 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_20 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_21 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_22 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_re_entry_5_23 h

theorem E_im_entry_5_0 (h : ℝ) :
    (E h 5 0).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_1 (h : ℝ) :
    (E h 5 1).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_2 (h : ℝ) :
    (E h 5 2).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_3 (h : ℝ) :
    (E h 5 3).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_4 (h : ℝ) :
    (E h 5 4).im = (-1 : ℝ) * imagEntry h := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_5 (h : ℝ) :
    (E h 5 5).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_6 (h : ℝ) :
    (E h 5 6).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_7 (h : ℝ) :
    (E h 5 7).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_8 (h : ℝ) :
    (E h 5 8).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_9 (h : ℝ) :
    (E h 5 9).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_10 (h : ℝ) :
    (E h 5 10).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_11 (h : ℝ) :
    (E h 5 11).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_12 (h : ℝ) :
    (E h 5 12).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_13 (h : ℝ) :
    (E h 5 13).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_14 (h : ℝ) :
    (E h 5 14).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_15 (h : ℝ) :
    (E h 5 15).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_16 (h : ℝ) :
    (E h 5 16).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_17 (h : ℝ) :
    (E h 5 17).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_18 (h : ℝ) :
    (E h 5 18).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_19 (h : ℝ) :
    (E h 5 19).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_20 (h : ℝ) :
    (E h 5 20).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_21 (h : ℝ) :
    (E h 5 21).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_22 (h : ℝ) :
    (E h 5 22).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_entry_5_23 (h : ℝ) :
    (E h 5 23).im = 0 := by
  simp only [E, gram, normal_form, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Fn_sq_row_5, Mn_sq_row_5, Mn_row_5]
  norm_num only [C4_row_5, C2_row_5, C1_row_5, C0_row_5,
    Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im]
  norm_num [diagEntry, imagEntry, c0Entry, c1Entry]
  <;> norm_num only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  <;> ring
  <;> simp only [or_true]

theorem E_im_row_5 (h : ℝ) (j : Fin 24) : (E h 5 j).im = if j = 4 then (-1 : ℝ) * imagEntry h else 0 := by
  fin_cases j

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_0 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_1 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_2 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_3 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_4 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_5 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_6 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_7 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_8 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_9 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_10 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_11 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_12 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_13 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_14 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_15 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_16 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_17 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_18 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_19 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_20 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_21 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_22 h

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using E_im_entry_5_23 h

end CPhysLow074Mode3Rows04_05Clearing240
