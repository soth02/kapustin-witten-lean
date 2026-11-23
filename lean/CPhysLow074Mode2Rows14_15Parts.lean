import CPhysLow074Mode2Rows14_15Core
set_option autoImplicit false
open KWCPhys363 CPhysOutputHermitianSymmetries134
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows14_15Clearing240
theorem E_parts (h : ℝ) (i j : Fin 24) :
    E h i j = (Areal h i j : ℂ) + Complex.I * (Bimag h i j : ℂ) := by
  have hs : (lift (G + a h • L)).conjTranspose = -lift (G + a h • L) := by
    rw [lift_conjTranspose]
    change lift ((F h).transpose) = -lift (F h)
    rw [F_skew, lift_neg]
  simp only [E, Fn, Mn, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hs]
  rw [show star (Complex.I * (2 : ℂ)) = -(Complex.I * (2 : ℂ)) from mode_star 2]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    ← lift_mul, Matrix.neg_mul, Matrix.mul_neg]
  apply Complex.ext <;>
    simp only [Areal, Bimag, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.neg_apply, lift, Matrix.map_apply, ofRealHom_apply,
      smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.neg_re,
      Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.neg_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  all_goals
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring
theorem E_re (h : ℝ) (i j : Fin 24) : (E h i j).re = Areal h i j := by
  rw [E_parts]
  simp
theorem E_im (h : ℝ) (i j : Fin 24) : (E h i j).im = Bimag h i j := by
  rw [E_parts]
  simp
noncomputable def Er (h : ℝ) : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
  Fin.addCases
    (fun a => Fin.addCases (fun b => (E h a b).re) (fun b => -(E h a b).im) c)
    (fun a => Fin.addCases (fun b => (E h a b).im) (fun b => (E h a b).re) c) r
end CPhysLow074Mode2Rows14_15Clearing240
