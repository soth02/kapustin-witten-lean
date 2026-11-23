import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import Mathlib.Tactic.Module
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows08_09Clearing240
open CPhysOutputHermitianSymmetries134

noncomputable def Fn (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (Complex.I * (3 : ℂ)) • 1 + lift (G + a h • L)
noncomputable def Mn : Matrix (Fin 24) (Fin 24) ℂ :=
  (3 : ℂ) • 1 - Complex.I • lift G
noncomputable def E (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) • ((Fn h).conjTranspose * Fn h) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 + (2 : ℂ) • Mn -
  ((h ^ 2 / p h : ℝ) : ℂ) • (Mn * Mn)

theorem gram (h : ℝ) : (Fn h).conjTranspose * Fn h =
    (9 : ℂ) • 1 - lift ((G + a h • L) * (G + a h • L)) -
    (6 * Complex.I) • lift (G + a h • L) := by
  have hs : (Fn h).conjTranspose = -Fn h := by
    simp only [Fn, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, lift_conjTranspose,
      show (G + a h • L).transpose = -(G + a h • L) from F_skew h,
      lift_neg]
    simp [add_comm]
  rw [hs]
  unfold Fn
  simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
    Matrix.mul_one, ← lift_mul]
  ext i j
  by_cases hij : i = j
  <;> apply Complex.ext
  <;> norm_num [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hij, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  <;> ring

theorem mn_square : Mn * Mn =
    (9 : ℂ) • 1 - lift (G * G) - (6 * Complex.I) • lift G := by
  unfold Mn
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one, ← lift_mul]
  ext i j
  by_cases hij : i = j
  <;> apply Complex.ext
  <;> norm_num [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hij, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  <;> ring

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

theorem normal_form (h r : ℝ) : ZPN209.litN h r =
    r^4 • C4 + (r^2*h^2) • C2 + (r*h^3) • C1 + h^4 • C0 :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r

theorem E_re (h : ℝ) (i j : Fin 24) : (E h i j).re =
    ((9 : ℝ) / p h + 1 / (4*h^2) + 6 - 9*h^2/p h) * (1 : Mat24) i j +
    (-1/p h + h^2/p h) * (G*G) i j +
    (-2*a h/p h) * (G*L) i j +
    (-(a h)^2/p h) * (L*L) i j +
    (h^2*(q h)^2)⁻¹ * ZPN209.litN h (s h) i j := by
  unfold E
  rw [gram, mn_square]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    ← frame_G_L_commute]
  simp only [lift_add, lift_smul]
  simp only [Mn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    lift, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  by_cases hij : i = j
  <;> norm_num [Matrix.one_apply, hij, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im]
  <;> ring

theorem E_im (h : ℝ) (i j : Fin 24) : (E h i j).im =
    (-6/p h - 2 + 6*h^2/p h) * G i j + (-6*a h/p h) * L i j := by
  unfold E
  rw [gram, mn_square]
  simp only [lift_add, lift_smul]
  simp only [Mn, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    lift, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  by_cases hij : i = j
  <;> norm_num [Matrix.one_apply, hij, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im]
  <;> ring

end CPhysLow074Mode3Rows08_09Clearing240
