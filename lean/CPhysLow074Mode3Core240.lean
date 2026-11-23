import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows06_07Clearing240
noncomputable def Fn (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (Complex.I * (3 : ℂ)) • 1 + CPhysOutputHermitianSymmetries134.lift (G + a h • L)
noncomputable def Mn : Matrix (Fin 24) (Fin 24) ℂ :=
  (3 : ℂ) • 1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G
noncomputable def E (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) • ((Fn h).conjTranspose * Fn h) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
    CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
  ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 + (2 : ℂ) • Mn -
  ((h ^ 2 / p h : ℝ) : ℂ) • (Mn * Mn)
noncomputable def Er (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases
    (fun a => Fin.addCases (fun b => (E h a b).re) (fun b => -(E h a b).im) c)
    (fun a => Fin.addCases (fun b => (E h a b).im) (fun b => (E h a b).re) c) r
theorem Fn_skew (h : ℝ) : (Fn h).conjTranspose = -Fn h := by
  have hm : star (Complex.I * (3 : ℂ)) = -(Complex.I * (3 : ℂ)) := by
    simpa using CPhysOutputHermitianSymmetries134.mode_star (3 : ℤ)
  have hf : (G + a h • L).transpose = -(G + a h • L) :=
    CPhysOutputHermitianSymmetries134.F_skew h
  unfold Fn
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    hm, CPhysOutputHermitianSymmetries134.lift_conjTranspose, hf,
    CPhysOutputHermitianSymmetries134.lift_neg]
  module

theorem E_entry (h : ℝ) (hp : p h ≠ 0) (hq : q h ≠ 0) (i j : Fin 24) :
  E h i j =
    (((15 + 1 / (4 * h ^ 2)) * (if i = j then 1 else 0) - (G * G) i j +
      (2 / q h) * ((G * L) i j + (L * G) i j) -
      (4 * p h / (q h) ^ 2) * (L * L) i j +
      (h ^ 2 * (q h) ^ 2)⁻¹ * ZPN209.litN h (s h) i j : ℝ) : ℂ) +
    Complex.I * ((-8 * G i j + (12 / q h) * L i j : ℝ) : ℂ) := by
  unfold E
  rw [Fn_skew]
  simp only [Matrix.neg_mul, Fn, Mn,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
    ← CPhysOutputHermitianSymmetries134.lift_mul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
  by_cases hij : i = j <;>
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im, hij, if_true, if_false] <;>
    simp only [a, div_eq_mul_inv, neg_mul, mul_neg, mul_zero, zero_mul,
      add_zero, zero_add, sub_zero, zero_sub, mul_one, one_mul] <;>
    field_simp [hp, hq] <;> simp only [p] <;> ring

theorem chart (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
  let h := 2 * z / (1 + z ^ 2)
  0 < h ∧ h < 1 ∧
    p h = (1 - z ^ 2) ^ 2 / (1 + z ^ 2) ^ 2 ∧
    s h = (1 - z ^ 2) / (1 + z ^ 2) ∧
    q h = (3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2) := by
  dsimp only
  have hd : 0 < 1 + z ^ 2 := by positivity
  have hb : 0 < 1 - z ^ 2 := by nlinarith
  have hh0 : 0 < 2 * z / (1 + z ^ 2) := div_pos (by positivity) hd
  have hh1 : 2 * z / (1 + z ^ 2) < 1 := by
    apply (div_lt_one hd).2
    nlinarith [sq_nonneg (1 - z)]
  have hp : p (2 * z / (1 + z ^ 2)) = (1 - z ^ 2) ^ 2 / (1 + z ^ 2) ^ 2 := by
    unfold p
    field_simp
    ring
  refine ⟨hh0, hh1, hp, ?_, ?_⟩
  · unfold s
    rw [hp, ← div_pow, Real.sqrt_sq (le_of_lt (div_pos hb hd))]
  · unfold q
    field_simp
    ring

end CPhysLow074Mode3Rows06_07Clearing240
