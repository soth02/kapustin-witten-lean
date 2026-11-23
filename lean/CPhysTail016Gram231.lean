import CPhysTail016Sparse231
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysTail016IsolatedRows231
open CPhysRiccatiBlock4Algebra146 (sum24)
open CPhysOutputHermitianSymmetries134 (lift)

noncomputable def mode (b : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  ((4 : ℂ) * Complex.I) • 1 + lift (G + b • L)

theorem g_row6 (j : Fin 24) : G 6 j = if j = 21 then 1 else 0 := by
  have hs := congrArg (fun A : Mat24 => A j 6) KWCPhysFrame007.G_skew
  simp only [Matrix.transpose_apply, Matrix.neg_apply,
    CPhysRiccatiBlock4Algebra146.g_col6] at hs
  split_ifs at hs ⊢ <;> linarith

theorem g_row21 (j : Fin 24) : G 21 j = if j = 6 then -1 else 0 := by
  have hs := congrArg (fun A : Mat24 => A j 21) KWCPhysFrame007.G_skew
  simp only [Matrix.transpose_apply, Matrix.neg_apply,
    CPhysRiccatiBlock4Algebra146.g_col21] at hs
  split_ifs at hs ⊢ <;> linarith

theorem mode_col6 (b : ℝ) (k : Fin 24) :
    mode b k 6 = (if k = 6 then 4 * Complex.I else 0) +
      (if k = 21 then -1 else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Matrix.one_apply, CPhysRiccatiBlock4Algebra146.g_col6,
    CPhysRiccatiBlock4Algebra146.l_col6, mul_zero, add_zero]
  by_cases h6 : k = 6 <;> by_cases h21 : k = 21 <;> simp [h6, h21]

theorem mode_col21 (b : ℝ) (k : Fin 24) :
    mode b k 21 = (if k = 21 then 4 * Complex.I else 0) +
      (if k = 6 then 1 else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Matrix.one_apply, CPhysRiccatiBlock4Algebra146.g_col21,
    CPhysRiccatiBlock4Algebra146.l_col21, mul_zero, add_zero]
  by_cases h6 : k = 6 <;> by_cases h21 : k = 21 <;> simp [h6, h21]

theorem mode_row6 (b : ℝ) (j : Fin 24) :
    mode b 6 j = (if j = 6 then 4 * Complex.I else 0) +
      (if j = 21 then 1 else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Matrix.one_apply, g_row6, l_row6, mul_zero, add_zero]
  by_cases h6 : j = 6 <;> by_cases h21 : j = 21 <;> simp [h6, h21, eq_comm]

theorem mode_row21 (b : ℝ) (j : Fin 24) :
    mode b 21 j = (if j = 21 then 4 * Complex.I else 0) +
      (if j = 6 then -1 else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Matrix.one_apply, g_row21, l_row21, mul_zero, add_zero]
  by_cases h6 : j = 6 <;> by_cases h21 : j = 21 <;> simp [h6, h21, eq_comm]

theorem gram_row6 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 6 j =
      (if j = 6 then 17 else 0) + (if j = 21 then -8 * Complex.I else 0) := by
  have hs : ((mode b).conjTranspose * mode b) 6 j =
      star (4 * Complex.I) * mode b 6 j - mode b 21 j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_col6, sum24]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
  rw [hs, mode_row6, mode_row21]
  by_cases h6 : j = 6 <;> by_cases h21 : j = 21 <;>
    simp [h6, h21] <;>
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

theorem gram_row21 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 21 j =
      (if j = 21 then 17 else 0) + (if j = 6 then 8 * Complex.I else 0) := by
  have hs : ((mode b).conjTranspose * mode b) 21 j =
      mode b 6 j + star (4 * Complex.I) * mode b 21 j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_col21, sum24]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  rw [hs, mode_row6, mode_row21]
  by_cases h6 : j = 6 <;> by_cases h21 : j = 21 <;>
    simp [h6, h21] <;>
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) •
    ((mode (a h)).conjTranspose * mode (a h) -
      (1 / 16 : ℂ) • ((mode 0).conjTranspose * mode 0)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) • 1

noncomputable def diagonal (h : ℝ) : ℝ :=
  255 / 16 * (p h)⁻¹ + 2 * (s h) ^ 4 * (h ^ 2 * (q h) ^ 2)⁻¹ +
    1 / (16 * h ^ 2) + 39 / 64

theorem real_pow_re (x : ℝ) (n : ℕ) : ((x : ℂ)^n).re = x^n := by
  rw [← Complex.ofReal_pow]
  rfl

theorem real_pow_im (x : ℝ) (n : ℕ) : ((x : ℂ)^n).im = 0 := by
  rw [← Complex.ofReal_pow]
  rfl

theorem residual_row6 (h : ℝ) (j : Fin 24) :
    residual h 6 j = (if j = 6 then (diagonal h : ℂ) else 0) +
      (if j = 21 then ((-15 / 2 * (p h)⁻¹ : ℝ) : ℂ) * Complex.I else 0) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row6, lift, Matrix.map_apply, n_row6, Matrix.one_apply]
  have hne : (6 : Fin 24) ≠ 21 := by decide
  by_cases h6 : j = 6 <;> by_cases h21 : j = 21 <;>
    simp only [h6, h21, hne, Ne.symm hne, eq_comm, ite_true, ite_false] <;>
    apply Complex.ext <;>
    simp only [diagonal, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.ofRealHom, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    norm_num [real_pow_re, real_pow_im] <;> ring

theorem residual_row21 (h : ℝ) (j : Fin 24) :
    residual h 21 j = (if j = 21 then (diagonal h : ℂ) else 0) +
      (if j = 6 then ((15 / 2 * (p h)⁻¹ : ℝ) : ℂ) * Complex.I else 0) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row21, lift, Matrix.map_apply, n_row21, Matrix.one_apply]
  have hne : (6 : Fin 24) ≠ 21 := by decide
  by_cases h6 : j = 6 <;> by_cases h21 : j = 21 <;>
    simp only [h6, h21, hne, Ne.symm hne, eq_comm, ite_true, ite_false] <;>
    apply Complex.ext <;>
    simp only [diagonal, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.ofRealHom, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    norm_num [real_pow_re, real_pow_im] <;> ring

noncomputable def realification (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases
    (fun a => Fin.addCases (fun b => (residual h a b).re)
      (fun b => -(residual h a b).im) c)
    (fun a => Fin.addCases (fun b => (residual h a b).im)
      (fun b => (residual h a b).re) c) r

end CPhysTail016IsolatedRows231
