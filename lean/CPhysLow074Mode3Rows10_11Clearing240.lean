import CPhysLow074Mode3Rows10_11Clearing240Base

set_option autoImplicit false

open KWCPhys363

open scoped Matrix BigOperators

namespace CPhysLow074Mode3Rows10_11Clearing240

open CPhysOutputHermitianSymmetries134 (lift)

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) • ((mode (a h)).conjTranspose * mode (a h)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 + (2 : ℂ) • mn -
  ((h ^ 2 / p h : ℝ) : ℂ) • (mn * mn)

noncomputable def realification (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases (motive := fun _ => ℝ)
    (fun a => Fin.addCases (motive := fun _ => ℝ) (fun b => (residual h a b).re) (fun b => -(residual h a b).im) c)
    (fun a => Fin.addCases (motive := fun _ => ℝ) (fun b => (residual h a b).im) (fun b => (residual h a b).re) c) r

noncomputable def scale (z : ℝ) : ℝ := 16 * z ^ 2 * (1-z ^ 2) ^ 2 * (3+10*z ^ 2+3*z ^ 4) ^ 2
theorem chart_p (z : ℝ) : p (2*z/(1+z^2)) = (1-z^2)^2/(1+z^2)^2 := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  unfold p
  field_simp
  <;> ring
theorem chart_s (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : s (2*z/(1+z^2)) = (1-z^2)/(1+z^2) := by
  have hb : (0 : ℝ) < 1-z^2 := by nlinarith
  unfold s
  rw [chart_p]
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  field_simp
theorem chart_q (z : ℝ) : q (2*z/(1+z^2)) = (3*z^4+10*z^2+3)/(3*(1+z^2)^2) := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  unfold q
  field_simp
  <;> ring

noncomputable def er10 (h : ℝ) (c : Fin 24) : ℝ := (p h)⁻¹ * gr10 (a h) c + (h^2*(q h)^2)⁻¹ * nr10 h (s h) c + (1/(4*h^2)+6) * (if c = 10 then (1 : ℝ) else 0) - (h^2/p h) * gr10 0 c

noncomputable def ei10 (h : ℝ) (c : Fin 24) : ℝ := (p h)⁻¹ * gi10 (a h) c - 2 * ((if c = 11 then (-1 : ℝ) else 0) + (if c = 19 then (-1 : ℝ) else 0)) - (h^2/p h) * gi10 0 c

theorem residual_row10_c0 (h : ℝ)  : residual h 10 (0 : Fin 24) = (er10 h (0 : Fin 24) : ℂ) + (ei10 h (0 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c1 (h : ℝ)  : residual h 10 (1 : Fin 24) = (er10 h (1 : Fin 24) : ℂ) + (ei10 h (1 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c2 (h : ℝ)  : residual h 10 (2 : Fin 24) = (er10 h (2 : Fin 24) : ℂ) + (ei10 h (2 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c3 (h : ℝ)  : residual h 10 (3 : Fin 24) = (er10 h (3 : Fin 24) : ℂ) + (ei10 h (3 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c4 (h : ℝ)  : residual h 10 (4 : Fin 24) = (er10 h (4 : Fin 24) : ℂ) + (ei10 h (4 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c5 (h : ℝ)  : residual h 10 (5 : Fin 24) = (er10 h (5 : Fin 24) : ℂ) + (ei10 h (5 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c6 (h : ℝ)  : residual h 10 (6 : Fin 24) = (er10 h (6 : Fin 24) : ℂ) + (ei10 h (6 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c7 (h : ℝ)  : residual h 10 (7 : Fin 24) = (er10 h (7 : Fin 24) : ℂ) + (ei10 h (7 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c8 (h : ℝ)  : residual h 10 (8 : Fin 24) = (er10 h (8 : Fin 24) : ℂ) + (ei10 h (8 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c9 (h : ℝ)  : residual h 10 (9 : Fin 24) = (er10 h (9 : Fin 24) : ℂ) + (ei10 h (9 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c10 (h : ℝ)  : residual h 10 (10 : Fin 24) = (er10 h (10 : Fin 24) : ℂ) + (ei10 h (10 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c11 (h : ℝ)  : residual h 10 (11 : Fin 24) = (er10 h (11 : Fin 24) : ℂ) + (ei10 h (11 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c12 (h : ℝ)  : residual h 10 (12 : Fin 24) = (er10 h (12 : Fin 24) : ℂ) + (ei10 h (12 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c13 (h : ℝ)  : residual h 10 (13 : Fin 24) = (er10 h (13 : Fin 24) : ℂ) + (ei10 h (13 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c14 (h : ℝ)  : residual h 10 (14 : Fin 24) = (er10 h (14 : Fin 24) : ℂ) + (ei10 h (14 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c15 (h : ℝ)  : residual h 10 (15 : Fin 24) = (er10 h (15 : Fin 24) : ℂ) + (ei10 h (15 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c16 (h : ℝ)  : residual h 10 (16 : Fin 24) = (er10 h (16 : Fin 24) : ℂ) + (ei10 h (16 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c17 (h : ℝ)  : residual h 10 (17 : Fin 24) = (er10 h (17 : Fin 24) : ℂ) + (ei10 h (17 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c18 (h : ℝ)  : residual h 10 (18 : Fin 24) = (er10 h (18 : Fin 24) : ℂ) + (ei10 h (18 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c19 (h : ℝ)  : residual h 10 (19 : Fin 24) = (er10 h (19 : Fin 24) : ℂ) + (ei10 h (19 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c20 (h : ℝ)  : residual h 10 (20 : Fin 24) = (er10 h (20 : Fin 24) : ℂ) + (ei10 h (20 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c21 (h : ℝ)  : residual h 10 (21 : Fin 24) = (er10 h (21 : Fin 24) : ℂ) + (ei10 h (21 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c22 (h : ℝ)  : residual h 10 (22 : Fin 24) = (er10 h (22 : Fin 24) : ℂ) + (ei10 h (22 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10_c23 (h : ℝ)  : residual h 10 (23 : Fin 24) = (er10 h (23 : Fin 24) : ℂ) + (ei10 h (23 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row10, lift, Matrix.map_apply, numerator_row10, mn,
    Matrix.one_apply, G_row10]
  apply Complex.ext <;>
    norm_num [er10, ei10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row10 (h : ℝ) (c : Fin 24) : residual h 10 c = (er10 h c : ℂ) + (ei10 h c : ℂ) * Complex.I  := by
  fin_cases c
  · exact residual_row10_c0 h
  · exact residual_row10_c1 h
  · exact residual_row10_c2 h
  · exact residual_row10_c3 h
  · exact residual_row10_c4 h
  · exact residual_row10_c5 h
  · exact residual_row10_c6 h
  · exact residual_row10_c7 h
  · exact residual_row10_c8 h
  · exact residual_row10_c9 h
  · exact residual_row10_c10 h
  · exact residual_row10_c11 h
  · exact residual_row10_c12 h
  · exact residual_row10_c13 h
  · exact residual_row10_c14 h
  · exact residual_row10_c15 h
  · exact residual_row10_c16 h
  · exact residual_row10_c17 h
  · exact residual_row10_c18 h
  · exact residual_row10_c19 h
  · exact residual_row10_c20 h
  · exact residual_row10_c21 h
  · exact residual_row10_c22 h
  · exact residual_row10_c23 h

noncomputable def pre10 (z : ℝ) (c : Fin 24) : ℝ := (if c = 5 then ((3072) * z ^ 3 + (-3072) * z ^ 5 + (-6144) * z ^ 7 + (6144) * z ^ 9 + (3072) * z ^ 11 + (-3072) * z ^ 13) else 0) + (if c = 10 then ((81) * z ^ 0 + (3372) * z ^ 2 + (15652) * z ^ 4 + (980) * z ^ 6 + (-40170) * z ^ 8 + (980) * z ^ 10 + (15652) * z ^ 12 + (3372) * z ^ 14 + (81) * z ^ 16) else 0) + (if c = 15 then ((72) * z ^ 0 + (864) * z ^ 2 + (-2016) * z ^ 4 + (-864) * z ^ 6 + (3888) * z ^ 8 + (-864) * z ^ 10 + (-2016) * z ^ 12 + (864) * z ^ 14 + (72) * z ^ 16) else 0) + (if c = 20 then ((-72) * z ^ 0 + (576) * z ^ 2 + (-5856) * z ^ 4 + (-1088) * z ^ 6 + (12880) * z ^ 8 + (-1088) * z ^ 10 + (-5856) * z ^ 12 + (576) * z ^ 14 + (-72) * z ^ 16) else 0)

theorem clear_re10_c0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (0 : Fin 24) = pre10 z (0 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (1 : Fin 24) = pre10 z (1 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (2 : Fin 24) = pre10 z (2 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (3 : Fin 24) = pre10 z (3 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (4 : Fin 24) = pre10 z (4 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (5 : Fin 24) = pre10 z (5 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (6 : Fin 24) = pre10 z (6 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (7 : Fin 24) = pre10 z (7 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (8 : Fin 24) = pre10 z (8 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (9 : Fin 24) = pre10 z (9 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (10 : Fin 24) = pre10 z (10 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (11 : Fin 24) = pre10 z (11 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (12 : Fin 24) = pre10 z (12 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (13 : Fin 24) = pre10 z (13 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (14 : Fin 24) = pre10 z (14 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (15 : Fin 24) = pre10 z (15 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (16 : Fin 24) = pre10 z (16 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (17 : Fin 24) = pre10 z (17 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (18 : Fin 24) = pre10 z (18 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (19 : Fin 24) = pre10 z (19 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (20 : Fin 24) = pre10 z (20 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (21 : Fin 24) = pre10 z (21 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (22 : Fin 24) = pre10 z (22 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10_c23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er10 (2*z/(1+z^2)) (23 : Fin 24) = pre10 z (23 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (c : Fin 24) :
    scale z * er10 (2*z/(1+z^2)) c = pre10 z c  := by
  fin_cases c
  · exact clear_re10_c0 z hz0 hz1
  · exact clear_re10_c1 z hz0 hz1
  · exact clear_re10_c2 z hz0 hz1
  · exact clear_re10_c3 z hz0 hz1
  · exact clear_re10_c4 z hz0 hz1
  · exact clear_re10_c5 z hz0 hz1
  · exact clear_re10_c6 z hz0 hz1
  · exact clear_re10_c7 z hz0 hz1
  · exact clear_re10_c8 z hz0 hz1
  · exact clear_re10_c9 z hz0 hz1
  · exact clear_re10_c10 z hz0 hz1
  · exact clear_re10_c11 z hz0 hz1
  · exact clear_re10_c12 z hz0 hz1
  · exact clear_re10_c13 z hz0 hz1
  · exact clear_re10_c14 z hz0 hz1
  · exact clear_re10_c15 z hz0 hz1
  · exact clear_re10_c16 z hz0 hz1
  · exact clear_re10_c17 z hz0 hz1
  · exact clear_re10_c18 z hz0 hz1
  · exact clear_re10_c19 z hz0 hz1
  · exact clear_re10_c20 z hz0 hz1
  · exact clear_re10_c21 z hz0 hz1
  · exact clear_re10_c22 z hz0 hz1
  · exact clear_re10_c23 z hz0 hz1

noncomputable def pim10 (z : ℝ) (c : Fin 24) : ℝ := (if c = 11 then ((-576) * z ^ 2 + (-384) * z ^ 4 + (2624) * z ^ 6 + (-3328) * z ^ 8 + (2624) * z ^ 10 + (-384) * z ^ 12 + (-576) * z ^ 14) else 0) + (if c = 19 then ((1152) * z ^ 2 + (5376) * z ^ 4 + (896) * z ^ 6 + (-14848) * z ^ 8 + (896) * z ^ 10 + (5376) * z ^ 12 + (1152) * z ^ 14) else 0)

theorem clear_im10_c0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (0 : Fin 24) = pim10 z (0 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (1 : Fin 24) = pim10 z (1 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (2 : Fin 24) = pim10 z (2 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (3 : Fin 24) = pim10 z (3 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (4 : Fin 24) = pim10 z (4 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (5 : Fin 24) = pim10 z (5 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (6 : Fin 24) = pim10 z (6 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (7 : Fin 24) = pim10 z (7 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (8 : Fin 24) = pim10 z (8 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (9 : Fin 24) = pim10 z (9 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (10 : Fin 24) = pim10 z (10 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (11 : Fin 24) = pim10 z (11 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (12 : Fin 24) = pim10 z (12 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (13 : Fin 24) = pim10 z (13 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (14 : Fin 24) = pim10 z (14 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (15 : Fin 24) = pim10 z (15 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (16 : Fin 24) = pim10 z (16 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (17 : Fin 24) = pim10 z (17 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (18 : Fin 24) = pim10 z (18 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (19 : Fin 24) = pim10 z (19 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (20 : Fin 24) = pim10 z (20 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (21 : Fin 24) = pim10 z (21 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (22 : Fin 24) = pim10 z (22 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10_c23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei10 (2*z/(1+z^2)) (23 : Fin 24) = pim10 z (23 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei10
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim10, gr10, gi10, nr10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (c : Fin 24) :
    scale z * ei10 (2*z/(1+z^2)) c = pim10 z c  := by
  fin_cases c
  · exact clear_im10_c0 z hz0 hz1
  · exact clear_im10_c1 z hz0 hz1
  · exact clear_im10_c2 z hz0 hz1
  · exact clear_im10_c3 z hz0 hz1
  · exact clear_im10_c4 z hz0 hz1
  · exact clear_im10_c5 z hz0 hz1
  · exact clear_im10_c6 z hz0 hz1
  · exact clear_im10_c7 z hz0 hz1
  · exact clear_im10_c8 z hz0 hz1
  · exact clear_im10_c9 z hz0 hz1
  · exact clear_im10_c10 z hz0 hz1
  · exact clear_im10_c11 z hz0 hz1
  · exact clear_im10_c12 z hz0 hz1
  · exact clear_im10_c13 z hz0 hz1
  · exact clear_im10_c14 z hz0 hz1
  · exact clear_im10_c15 z hz0 hz1
  · exact clear_im10_c16 z hz0 hz1
  · exact clear_im10_c17 z hz0 hz1
  · exact clear_im10_c18 z hz0 hz1
  · exact clear_im10_c19 z hz0 hz1
  · exact clear_im10_c20 z hz0 hz1
  · exact clear_im10_c21 z hz0 hz1
  · exact clear_im10_c22 z hz0 hz1
  · exact clear_im10_c23 z hz0 hz1

noncomputable def er11 (h : ℝ) (c : Fin 24) : ℝ := (p h)⁻¹ * gr11 (a h) c + (h^2*(q h)^2)⁻¹ * nr11 h (s h) c + (1/(4*h^2)+6) * (if c = 11 then (1 : ℝ) else 0) - (h^2/p h) * gr11 0 c

noncomputable def ei11 (h : ℝ) (c : Fin 24) : ℝ := (p h)⁻¹ * gi11 (a h) c - 2 * ((if c = 10 then (1 : ℝ) else 0) + (if c = 20 then (-1 : ℝ) else 0)) - (h^2/p h) * gi11 0 c

theorem residual_row11_c0 (h : ℝ)  : residual h 11 (0 : Fin 24) = (er11 h (0 : Fin 24) : ℂ) + (ei11 h (0 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c1 (h : ℝ)  : residual h 11 (1 : Fin 24) = (er11 h (1 : Fin 24) : ℂ) + (ei11 h (1 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c2 (h : ℝ)  : residual h 11 (2 : Fin 24) = (er11 h (2 : Fin 24) : ℂ) + (ei11 h (2 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c3 (h : ℝ)  : residual h 11 (3 : Fin 24) = (er11 h (3 : Fin 24) : ℂ) + (ei11 h (3 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c4 (h : ℝ)  : residual h 11 (4 : Fin 24) = (er11 h (4 : Fin 24) : ℂ) + (ei11 h (4 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c5 (h : ℝ)  : residual h 11 (5 : Fin 24) = (er11 h (5 : Fin 24) : ℂ) + (ei11 h (5 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c6 (h : ℝ)  : residual h 11 (6 : Fin 24) = (er11 h (6 : Fin 24) : ℂ) + (ei11 h (6 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c7 (h : ℝ)  : residual h 11 (7 : Fin 24) = (er11 h (7 : Fin 24) : ℂ) + (ei11 h (7 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c8 (h : ℝ)  : residual h 11 (8 : Fin 24) = (er11 h (8 : Fin 24) : ℂ) + (ei11 h (8 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c9 (h : ℝ)  : residual h 11 (9 : Fin 24) = (er11 h (9 : Fin 24) : ℂ) + (ei11 h (9 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c10 (h : ℝ)  : residual h 11 (10 : Fin 24) = (er11 h (10 : Fin 24) : ℂ) + (ei11 h (10 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c11 (h : ℝ)  : residual h 11 (11 : Fin 24) = (er11 h (11 : Fin 24) : ℂ) + (ei11 h (11 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c12 (h : ℝ)  : residual h 11 (12 : Fin 24) = (er11 h (12 : Fin 24) : ℂ) + (ei11 h (12 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c13 (h : ℝ)  : residual h 11 (13 : Fin 24) = (er11 h (13 : Fin 24) : ℂ) + (ei11 h (13 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c14 (h : ℝ)  : residual h 11 (14 : Fin 24) = (er11 h (14 : Fin 24) : ℂ) + (ei11 h (14 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c15 (h : ℝ)  : residual h 11 (15 : Fin 24) = (er11 h (15 : Fin 24) : ℂ) + (ei11 h (15 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c16 (h : ℝ)  : residual h 11 (16 : Fin 24) = (er11 h (16 : Fin 24) : ℂ) + (ei11 h (16 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c17 (h : ℝ)  : residual h 11 (17 : Fin 24) = (er11 h (17 : Fin 24) : ℂ) + (ei11 h (17 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c18 (h : ℝ)  : residual h 11 (18 : Fin 24) = (er11 h (18 : Fin 24) : ℂ) + (ei11 h (18 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c19 (h : ℝ)  : residual h 11 (19 : Fin 24) = (er11 h (19 : Fin 24) : ℂ) + (ei11 h (19 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c20 (h : ℝ)  : residual h 11 (20 : Fin 24) = (er11 h (20 : Fin 24) : ℂ) + (ei11 h (20 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c21 (h : ℝ)  : residual h 11 (21 : Fin 24) = (er11 h (21 : Fin 24) : ℂ) + (ei11 h (21 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c22 (h : ℝ)  : residual h 11 (22 : Fin 24) = (er11 h (22 : Fin 24) : ℂ) + (ei11 h (22 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11_c23 (h : ℝ)  : residual h 11 (23 : Fin 24) = (er11 h (23 : Fin 24) : ℂ) + (ei11 h (23 : Fin 24) : ℂ) * Complex.I  := by
  unfold residual
  rw [mn_square]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row11, lift, Matrix.map_apply, numerator_row11, mn,
    Matrix.one_apply, G_row11]
  apply Complex.ext <;>
    norm_num [er11, ei11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      real_pow_re, real_pow_im] <;> ring

theorem residual_row11 (h : ℝ) (c : Fin 24) : residual h 11 c = (er11 h c : ℂ) + (ei11 h c : ℂ) * Complex.I  := by
  fin_cases c
  · exact residual_row11_c0 h
  · exact residual_row11_c1 h
  · exact residual_row11_c2 h
  · exact residual_row11_c3 h
  · exact residual_row11_c4 h
  · exact residual_row11_c5 h
  · exact residual_row11_c6 h
  · exact residual_row11_c7 h
  · exact residual_row11_c8 h
  · exact residual_row11_c9 h
  · exact residual_row11_c10 h
  · exact residual_row11_c11 h
  · exact residual_row11_c12 h
  · exact residual_row11_c13 h
  · exact residual_row11_c14 h
  · exact residual_row11_c15 h
  · exact residual_row11_c16 h
  · exact residual_row11_c17 h
  · exact residual_row11_c18 h
  · exact residual_row11_c19 h
  · exact residual_row11_c20 h
  · exact residual_row11_c21 h
  · exact residual_row11_c22 h
  · exact residual_row11_c23 h

noncomputable def pre11 (z : ℝ) (c : Fin 24) : ℝ := (if c = 4 then ((-3072) * z ^ 3 + (3072) * z ^ 5 + (6144) * z ^ 7 + (-6144) * z ^ 9 + (-3072) * z ^ 11 + (3072) * z ^ 13) else 0) + (if c = 11 then ((81) * z ^ 0 + (3372) * z ^ 2 + (15652) * z ^ 4 + (980) * z ^ 6 + (-40170) * z ^ 8 + (980) * z ^ 10 + (15652) * z ^ 12 + (3372) * z ^ 14 + (81) * z ^ 16) else 0) + (if c = 12 then ((-72) * z ^ 0 + (-864) * z ^ 2 + (2016) * z ^ 4 + (864) * z ^ 6 + (-3888) * z ^ 8 + (864) * z ^ 10 + (2016) * z ^ 12 + (-864) * z ^ 14 + (-72) * z ^ 16) else 0) + (if c = 19 then ((72) * z ^ 0 + (-576) * z ^ 2 + (5856) * z ^ 4 + (1088) * z ^ 6 + (-12880) * z ^ 8 + (1088) * z ^ 10 + (5856) * z ^ 12 + (-576) * z ^ 14 + (72) * z ^ 16) else 0)

theorem clear_re11_c0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (0 : Fin 24) = pre11 z (0 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (1 : Fin 24) = pre11 z (1 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (2 : Fin 24) = pre11 z (2 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (3 : Fin 24) = pre11 z (3 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (4 : Fin 24) = pre11 z (4 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (5 : Fin 24) = pre11 z (5 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (6 : Fin 24) = pre11 z (6 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (7 : Fin 24) = pre11 z (7 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (8 : Fin 24) = pre11 z (8 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (9 : Fin 24) = pre11 z (9 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (10 : Fin 24) = pre11 z (10 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (11 : Fin 24) = pre11 z (11 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (12 : Fin 24) = pre11 z (12 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (13 : Fin 24) = pre11 z (13 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (14 : Fin 24) = pre11 z (14 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (15 : Fin 24) = pre11 z (15 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (16 : Fin 24) = pre11 z (16 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (17 : Fin 24) = pre11 z (17 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (18 : Fin 24) = pre11 z (18 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (19 : Fin 24) = pre11 z (19 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (20 : Fin 24) = pre11 z (20 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (21 : Fin 24) = pre11 z (21 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (22 : Fin 24) = pre11 z (22 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11_c23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * er11 (2*z/(1+z^2)) (23 : Fin 24) = pre11 z (23 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold er11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pre11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_re11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (c : Fin 24) :
    scale z * er11 (2*z/(1+z^2)) c = pre11 z c  := by
  fin_cases c
  · exact clear_re11_c0 z hz0 hz1
  · exact clear_re11_c1 z hz0 hz1
  · exact clear_re11_c2 z hz0 hz1
  · exact clear_re11_c3 z hz0 hz1
  · exact clear_re11_c4 z hz0 hz1
  · exact clear_re11_c5 z hz0 hz1
  · exact clear_re11_c6 z hz0 hz1
  · exact clear_re11_c7 z hz0 hz1
  · exact clear_re11_c8 z hz0 hz1
  · exact clear_re11_c9 z hz0 hz1
  · exact clear_re11_c10 z hz0 hz1
  · exact clear_re11_c11 z hz0 hz1
  · exact clear_re11_c12 z hz0 hz1
  · exact clear_re11_c13 z hz0 hz1
  · exact clear_re11_c14 z hz0 hz1
  · exact clear_re11_c15 z hz0 hz1
  · exact clear_re11_c16 z hz0 hz1
  · exact clear_re11_c17 z hz0 hz1
  · exact clear_re11_c18 z hz0 hz1
  · exact clear_re11_c19 z hz0 hz1
  · exact clear_re11_c20 z hz0 hz1
  · exact clear_re11_c21 z hz0 hz1
  · exact clear_re11_c22 z hz0 hz1
  · exact clear_re11_c23 z hz0 hz1

noncomputable def pim11 (z : ℝ) (c : Fin 24) : ℝ := (if c = 10 then ((576) * z ^ 2 + (384) * z ^ 4 + (-2624) * z ^ 6 + (3328) * z ^ 8 + (-2624) * z ^ 10 + (384) * z ^ 12 + (576) * z ^ 14) else 0) + (if c = 20 then ((1152) * z ^ 2 + (5376) * z ^ 4 + (896) * z ^ 6 + (-14848) * z ^ 8 + (896) * z ^ 10 + (5376) * z ^ 12 + (1152) * z ^ 14) else 0)

theorem clear_im11_c0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (0 : Fin 24) = pim11 z (0 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (1 : Fin 24) = pim11 z (1 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (2 : Fin 24) = pim11 z (2 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (3 : Fin 24) = pim11 z (3 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (4 : Fin 24) = pim11 z (4 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (5 : Fin 24) = pim11 z (5 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (6 : Fin 24) = pim11 z (6 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (7 : Fin 24) = pim11 z (7 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (8 : Fin 24) = pim11 z (8 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (9 : Fin 24) = pim11 z (9 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (10 : Fin 24) = pim11 z (10 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (11 : Fin 24) = pim11 z (11 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (12 : Fin 24) = pim11 z (12 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (13 : Fin 24) = pim11 z (13 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (14 : Fin 24) = pim11 z (14 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (15 : Fin 24) = pim11 z (15 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (16 : Fin 24) = pim11 z (16 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (17 : Fin 24) = pim11 z (17 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (18 : Fin 24) = pim11 z (18 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (19 : Fin 24) = pim11 z (19 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (20 : Fin 24) = pim11 z (20 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (21 : Fin 24) = pim11 z (21 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (22 : Fin 24) = pim11 z (22 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11_c23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)  :
    scale z * ei11 (2*z/(1+z^2)) (23 : Fin 24) = pim11 z (23 : Fin 24)  := by
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold ei11
  simp only [a, chart_p, chart_s z hz0 hz1, chart_q]
  norm_num [scale, pim11, gr11, gi11, nr11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    field_simp [hd, hb, hk, hz] <;> ring

theorem clear_im11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (c : Fin 24) :
    scale z * ei11 (2*z/(1+z^2)) c = pim11 z c  := by
  fin_cases c
  · exact clear_im11_c0 z hz0 hz1
  · exact clear_im11_c1 z hz0 hz1
  · exact clear_im11_c2 z hz0 hz1
  · exact clear_im11_c3 z hz0 hz1
  · exact clear_im11_c4 z hz0 hz1
  · exact clear_im11_c5 z hz0 hz1
  · exact clear_im11_c6 z hz0 hz1
  · exact clear_im11_c7 z hz0 hz1
  · exact clear_im11_c8 z hz0 hz1
  · exact clear_im11_c9 z hz0 hz1
  · exact clear_im11_c10 z hz0 hz1
  · exact clear_im11_c11 z hz0 hz1
  · exact clear_im11_c12 z hz0 hz1
  · exact clear_im11_c13 z hz0 hz1
  · exact clear_im11_c14 z hz0 hz1
  · exact clear_im11_c15 z hz0 hz1
  · exact clear_im11_c16 z hz0 hz1
  · exact clear_im11_c17 z hz0 hz1
  · exact clear_im11_c18 z hz0 hz1
  · exact clear_im11_c19 z hz0 hz1
  · exact clear_im11_c20 z hz0 hz1
  · exact clear_im11_c21 z hz0 hz1
  · exact clear_im11_c22 z hz0 hz1
  · exact clear_im11_c23 z hz0 hz1

noncomputable def idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]

noncomputable def tab : Fin 8 → B557.Raw3 := ![B074.Q_n3g0, B074.Q_n3g1, B074.Q_n3g2, B074.Q_n3g3, B074.Q_n3g4, B074.Q_n3g5, B074.Q_n3g6, B074.Q_n3g7]

noncomputable def Q (z : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ := fun i j =>
  ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
    B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z else 0

noncomputable def qp10 (z : ℝ) (j : Fin (24+24)) : ℝ := (if j = 5 then ((3072) * z ^ 3 + (-3072) * z ^ 5 + (-6144) * z ^ 7 + (6144) * z ^ 9 + (3072) * z ^ 11 + (-3072) * z ^ 13) else 0) + (if j = 10 then ((81) * z ^ 0 + (3372) * z ^ 2 + (15652) * z ^ 4 + (980) * z ^ 6 + (-40170) * z ^ 8 + (980) * z ^ 10 + (15652) * z ^ 12 + (3372) * z ^ 14 + (81) * z ^ 16) else 0) + (if j = 15 then ((72) * z ^ 0 + (864) * z ^ 2 + (-2016) * z ^ 4 + (-864) * z ^ 6 + (3888) * z ^ 8 + (-864) * z ^ 10 + (-2016) * z ^ 12 + (864) * z ^ 14 + (72) * z ^ 16) else 0) + (if j = 20 then ((-72) * z ^ 0 + (576) * z ^ 2 + (-5856) * z ^ 4 + (-1088) * z ^ 6 + (12880) * z ^ 8 + (-1088) * z ^ 10 + (-5856) * z ^ 12 + (576) * z ^ 14 + (-72) * z ^ 16) else 0) + (if j = 35 then ((576) * z ^ 2 + (384) * z ^ 4 + (-2624) * z ^ 6 + (3328) * z ^ 8 + (-2624) * z ^ 10 + (384) * z ^ 12 + (576) * z ^ 14) else 0) + (if j = 43 then ((-1152) * z ^ 2 + (-5376) * z ^ 4 + (-896) * z ^ 6 + (14848) * z ^ 8 + (-896) * z ^ 10 + (-5376) * z ^ 12 + (-1152) * z ^ 14) else 0)

theorem q_embed10_c0 (z : ℝ)  : Q z 10 (0 : Fin 48) = B557.pev (if (0 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (0 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c1 (z : ℝ)  : Q z 10 (1 : Fin 48) = B557.pev (if (1 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (1 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c2 (z : ℝ)  : Q z 10 (2 : Fin 48) = B557.pev (if (2 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (2 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c3 (z : ℝ)  : Q z 10 (3 : Fin 48) = B557.pev (if (3 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (3 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c4 (z : ℝ)  : Q z 10 (4 : Fin 48) = B557.pev (if (4 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (4 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c5 (z : ℝ)  : Q z 10 (5 : Fin 48) = B557.pev (if (5 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (5 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c6 (z : ℝ)  : Q z 10 (6 : Fin 48) = B557.pev (if (6 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (6 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c7 (z : ℝ)  : Q z 10 (7 : Fin 48) = B557.pev (if (7 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (7 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c8 (z : ℝ)  : Q z 10 (8 : Fin 48) = B557.pev (if (8 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (8 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c9 (z : ℝ)  : Q z 10 (9 : Fin 48) = B557.pev (if (9 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (9 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c10 (z : ℝ)  : Q z 10 (10 : Fin 48) = B557.pev (if (10 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (10 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c11 (z : ℝ)  : Q z 10 (11 : Fin 48) = B557.pev (if (11 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (11 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c12 (z : ℝ)  : Q z 10 (12 : Fin 48) = B557.pev (if (12 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (12 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c13 (z : ℝ)  : Q z 10 (13 : Fin 48) = B557.pev (if (13 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (13 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c14 (z : ℝ)  : Q z 10 (14 : Fin 48) = B557.pev (if (14 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (14 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c15 (z : ℝ)  : Q z 10 (15 : Fin 48) = B557.pev (if (15 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (15 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c16 (z : ℝ)  : Q z 10 (16 : Fin 48) = B557.pev (if (16 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (16 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c17 (z : ℝ)  : Q z 10 (17 : Fin 48) = B557.pev (if (17 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (17 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c18 (z : ℝ)  : Q z 10 (18 : Fin 48) = B557.pev (if (18 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (18 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c19 (z : ℝ)  : Q z 10 (19 : Fin 48) = B557.pev (if (19 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (19 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c20 (z : ℝ)  : Q z 10 (20 : Fin 48) = B557.pev (if (20 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (20 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c21 (z : ℝ)  : Q z 10 (21 : Fin 48) = B557.pev (if (21 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (21 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c22 (z : ℝ)  : Q z 10 (22 : Fin 48) = B557.pev (if (22 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (22 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c23 (z : ℝ)  : Q z 10 (23 : Fin 48) = B557.pev (if (23 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (23 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c24 (z : ℝ)  : Q z 10 (24 : Fin 48) = B557.pev (if (24 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (24 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c25 (z : ℝ)  : Q z 10 (25 : Fin 48) = B557.pev (if (25 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (25 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c26 (z : ℝ)  : Q z 10 (26 : Fin 48) = B557.pev (if (26 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (26 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c27 (z : ℝ)  : Q z 10 (27 : Fin 48) = B557.pev (if (27 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (27 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c28 (z : ℝ)  : Q z 10 (28 : Fin 48) = B557.pev (if (28 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (28 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c29 (z : ℝ)  : Q z 10 (29 : Fin 48) = B557.pev (if (29 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (29 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c30 (z : ℝ)  : Q z 10 (30 : Fin 48) = B557.pev (if (30 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (30 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c31 (z : ℝ)  : Q z 10 (31 : Fin 48) = B557.pev (if (31 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (31 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c32 (z : ℝ)  : Q z 10 (32 : Fin 48) = B557.pev (if (32 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (32 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c33 (z : ℝ)  : Q z 10 (33 : Fin 48) = B557.pev (if (33 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (33 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c34 (z : ℝ)  : Q z 10 (34 : Fin 48) = B557.pev (if (34 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (34 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c35 (z : ℝ)  : Q z 10 (35 : Fin 48) = B557.pev (if (35 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (35 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c36 (z : ℝ)  : Q z 10 (36 : Fin 48) = B557.pev (if (36 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (36 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c37 (z : ℝ)  : Q z 10 (37 : Fin 48) = B557.pev (if (37 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (37 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c38 (z : ℝ)  : Q z 10 (38 : Fin 48) = B557.pev (if (38 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (38 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c39 (z : ℝ)  : Q z 10 (39 : Fin 48) = B557.pev (if (39 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (39 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c40 (z : ℝ)  : Q z 10 (40 : Fin 48) = B557.pev (if (40 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (40 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c41 (z : ℝ)  : Q z 10 (41 : Fin 48) = B557.pev (if (41 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (41 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c42 (z : ℝ)  : Q z 10 (42 : Fin 48) = B557.pev (if (42 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (42 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c43 (z : ℝ)  : Q z 10 (43 : Fin 48) = B557.pev (if (43 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (43 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c44 (z : ℝ)  : Q z 10 (44 : Fin 48) = B557.pev (if (44 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (44 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c45 (z : ℝ)  : Q z 10 (45 : Fin 48) = B557.pev (if (45 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (45 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c46 (z : ℝ)  : Q z 10 (46 : Fin 48) = B557.pev (if (46 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (46 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10_c47 (z : ℝ)  : Q z 10 (47 : Fin 48) = B557.pev (if (47 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (47 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed10 (z : ℝ) (j : Fin (24+24)) : Q z 10 j = B557.pev (if j.val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf j.val) else []) z  := by
  fin_cases j
  · exact q_embed10_c0 z
  · exact q_embed10_c1 z
  · exact q_embed10_c2 z
  · exact q_embed10_c3 z
  · exact q_embed10_c4 z
  · exact q_embed10_c5 z
  · exact q_embed10_c6 z
  · exact q_embed10_c7 z
  · exact q_embed10_c8 z
  · exact q_embed10_c9 z
  · exact q_embed10_c10 z
  · exact q_embed10_c11 z
  · exact q_embed10_c12 z
  · exact q_embed10_c13 z
  · exact q_embed10_c14 z
  · exact q_embed10_c15 z
  · exact q_embed10_c16 z
  · exact q_embed10_c17 z
  · exact q_embed10_c18 z
  · exact q_embed10_c19 z
  · exact q_embed10_c20 z
  · exact q_embed10_c21 z
  · exact q_embed10_c22 z
  · exact q_embed10_c23 z
  · exact q_embed10_c24 z
  · exact q_embed10_c25 z
  · exact q_embed10_c26 z
  · exact q_embed10_c27 z
  · exact q_embed10_c28 z
  · exact q_embed10_c29 z
  · exact q_embed10_c30 z
  · exact q_embed10_c31 z
  · exact q_embed10_c32 z
  · exact q_embed10_c33 z
  · exact q_embed10_c34 z
  · exact q_embed10_c35 z
  · exact q_embed10_c36 z
  · exact q_embed10_c37 z
  · exact q_embed10_c38 z
  · exact q_embed10_c39 z
  · exact q_embed10_c40 z
  · exact q_embed10_c41 z
  · exact q_embed10_c42 z
  · exact q_embed10_c43 z
  · exact q_embed10_c44 z
  · exact q_embed10_c45 z
  · exact q_embed10_c46 z
  · exact q_embed10_c47 z

theorem q_lists10 : ∀ j : Fin (24+24), (if j.val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 2 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf j.val) else []) = if j = 5 then [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] else if j = 10 then [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] else if j = 15 then [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] else if j = 20 then [-72, 0, 576, 0, -5856, 0, -1088, 0, 12880, 0, -1088, 0, -5856, 0, 576, 0, -72] else if j = 35 then [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] else if j = 43 then [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] else if j.val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else [] := by
  decide +kernel

theorem q_row10_c0 (z : ℝ)  : Q z 10 (0 : Fin 48) = qp10 z (0 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c1 (z : ℝ)  : Q z 10 (1 : Fin 48) = qp10 z (1 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c2 (z : ℝ)  : Q z 10 (2 : Fin 48) = qp10 z (2 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c3 (z : ℝ)  : Q z 10 (3 : Fin 48) = qp10 z (3 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c4 (z : ℝ)  : Q z 10 (4 : Fin 48) = qp10 z (4 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c5 (z : ℝ)  : Q z 10 (5 : Fin 48) = qp10 z (5 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c6 (z : ℝ)  : Q z 10 (6 : Fin 48) = qp10 z (6 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c7 (z : ℝ)  : Q z 10 (7 : Fin 48) = qp10 z (7 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c8 (z : ℝ)  : Q z 10 (8 : Fin 48) = qp10 z (8 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c9 (z : ℝ)  : Q z 10 (9 : Fin 48) = qp10 z (9 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c10 (z : ℝ)  : Q z 10 (10 : Fin 48) = qp10 z (10 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c11 (z : ℝ)  : Q z 10 (11 : Fin 48) = qp10 z (11 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c12 (z : ℝ)  : Q z 10 (12 : Fin 48) = qp10 z (12 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c13 (z : ℝ)  : Q z 10 (13 : Fin 48) = qp10 z (13 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c14 (z : ℝ)  : Q z 10 (14 : Fin 48) = qp10 z (14 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c15 (z : ℝ)  : Q z 10 (15 : Fin 48) = qp10 z (15 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c16 (z : ℝ)  : Q z 10 (16 : Fin 48) = qp10 z (16 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c17 (z : ℝ)  : Q z 10 (17 : Fin 48) = qp10 z (17 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c18 (z : ℝ)  : Q z 10 (18 : Fin 48) = qp10 z (18 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c19 (z : ℝ)  : Q z 10 (19 : Fin 48) = qp10 z (19 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c20 (z : ℝ)  : Q z 10 (20 : Fin 48) = qp10 z (20 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c21 (z : ℝ)  : Q z 10 (21 : Fin 48) = qp10 z (21 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c22 (z : ℝ)  : Q z 10 (22 : Fin 48) = qp10 z (22 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c23 (z : ℝ)  : Q z 10 (23 : Fin 48) = qp10 z (23 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c24 (z : ℝ)  : Q z 10 (24 : Fin 48) = qp10 z (24 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c25 (z : ℝ)  : Q z 10 (25 : Fin 48) = qp10 z (25 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c26 (z : ℝ)  : Q z 10 (26 : Fin 48) = qp10 z (26 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c27 (z : ℝ)  : Q z 10 (27 : Fin 48) = qp10 z (27 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c28 (z : ℝ)  : Q z 10 (28 : Fin 48) = qp10 z (28 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c29 (z : ℝ)  : Q z 10 (29 : Fin 48) = qp10 z (29 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c30 (z : ℝ)  : Q z 10 (30 : Fin 48) = qp10 z (30 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c31 (z : ℝ)  : Q z 10 (31 : Fin 48) = qp10 z (31 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c32 (z : ℝ)  : Q z 10 (32 : Fin 48) = qp10 z (32 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c33 (z : ℝ)  : Q z 10 (33 : Fin 48) = qp10 z (33 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c34 (z : ℝ)  : Q z 10 (34 : Fin 48) = qp10 z (34 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c35 (z : ℝ)  : Q z 10 (35 : Fin 48) = qp10 z (35 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c36 (z : ℝ)  : Q z 10 (36 : Fin 48) = qp10 z (36 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c37 (z : ℝ)  : Q z 10 (37 : Fin 48) = qp10 z (37 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c38 (z : ℝ)  : Q z 10 (38 : Fin 48) = qp10 z (38 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c39 (z : ℝ)  : Q z 10 (39 : Fin 48) = qp10 z (39 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c40 (z : ℝ)  : Q z 10 (40 : Fin 48) = qp10 z (40 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c41 (z : ℝ)  : Q z 10 (41 : Fin 48) = qp10 z (41 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c42 (z : ℝ)  : Q z 10 (42 : Fin 48) = qp10 z (42 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c43 (z : ℝ)  : Q z 10 (43 : Fin 48) = qp10 z (43 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c44 (z : ℝ)  : Q z 10 (44 : Fin 48) = qp10 z (44 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c45 (z : ℝ)  : Q z 10 (45 : Fin 48) = qp10 z (45 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c46 (z : ℝ)  : Q z 10 (46 : Fin 48) = qp10 z (46 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10_c47 (z : ℝ)  : Q z 10 (47 : Fin 48) = qp10 z (47 : Fin 48)  := by
  rw [q_embed10, q_lists10]
  norm_num [qp10, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row10 (z : ℝ) (j : Fin (24+24)) : Q z 10 j = qp10 z j  := by
  fin_cases j
  · exact q_row10_c0 z
  · exact q_row10_c1 z
  · exact q_row10_c2 z
  · exact q_row10_c3 z
  · exact q_row10_c4 z
  · exact q_row10_c5 z
  · exact q_row10_c6 z
  · exact q_row10_c7 z
  · exact q_row10_c8 z
  · exact q_row10_c9 z
  · exact q_row10_c10 z
  · exact q_row10_c11 z
  · exact q_row10_c12 z
  · exact q_row10_c13 z
  · exact q_row10_c14 z
  · exact q_row10_c15 z
  · exact q_row10_c16 z
  · exact q_row10_c17 z
  · exact q_row10_c18 z
  · exact q_row10_c19 z
  · exact q_row10_c20 z
  · exact q_row10_c21 z
  · exact q_row10_c22 z
  · exact q_row10_c23 z
  · exact q_row10_c24 z
  · exact q_row10_c25 z
  · exact q_row10_c26 z
  · exact q_row10_c27 z
  · exact q_row10_c28 z
  · exact q_row10_c29 z
  · exact q_row10_c30 z
  · exact q_row10_c31 z
  · exact q_row10_c32 z
  · exact q_row10_c33 z
  · exact q_row10_c34 z
  · exact q_row10_c35 z
  · exact q_row10_c36 z
  · exact q_row10_c37 z
  · exact q_row10_c38 z
  · exact q_row10_c39 z
  · exact q_row10_c40 z
  · exact q_row10_c41 z
  · exact q_row10_c42 z
  · exact q_row10_c43 z
  · exact q_row10_c44 z
  · exact q_row10_c45 z
  · exact q_row10_c46 z
  · exact q_row10_c47 z

theorem castLT10 (hh : (10 : Fin (24+24)).val < 24) :
    (Fin.castLT (10 : Fin (24+24)) hh : Fin 24) = 10 := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]
theorem subNat34 (hh : 24 ≤ (34 : Fin (24+24)).val) :
    Fin.subNat 24 (34 : Fin (24+24)) hh = (10 : Fin 24) := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]

theorem realification_row10_c0 (h : ℝ)  : realification h 10 (0 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (0 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c1 (h : ℝ)  : realification h 10 (1 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (1 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c2 (h : ℝ)  : realification h 10 (2 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (2 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c3 (h : ℝ)  : realification h 10 (3 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (3 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c4 (h : ℝ)  : realification h 10 (4 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (4 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c5 (h : ℝ)  : realification h 10 (5 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (5 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c6 (h : ℝ)  : realification h 10 (6 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (6 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c7 (h : ℝ)  : realification h 10 (7 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (7 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c8 (h : ℝ)  : realification h 10 (8 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (8 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c9 (h : ℝ)  : realification h 10 (9 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (9 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c10 (h : ℝ)  : realification h 10 (10 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (10 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c11 (h : ℝ)  : realification h 10 (11 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (11 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c12 (h : ℝ)  : realification h 10 (12 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (12 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c13 (h : ℝ)  : realification h 10 (13 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (13 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c14 (h : ℝ)  : realification h 10 (14 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (14 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c15 (h : ℝ)  : realification h 10 (15 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (15 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c16 (h : ℝ)  : realification h 10 (16 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (16 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c17 (h : ℝ)  : realification h 10 (17 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (17 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c18 (h : ℝ)  : realification h 10 (18 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (18 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c19 (h : ℝ)  : realification h 10 (19 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (19 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c20 (h : ℝ)  : realification h 10 (20 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (20 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c21 (h : ℝ)  : realification h 10 (21 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (21 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c22 (h : ℝ)  : realification h 10 (22 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (22 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c23 (h : ℝ)  : realification h 10 (23 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (23 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c24 (h : ℝ)  : realification h 10 (24 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (24 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c25 (h : ℝ)  : realification h 10 (25 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (25 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c26 (h : ℝ)  : realification h 10 (26 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (26 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c27 (h : ℝ)  : realification h 10 (27 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (27 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c28 (h : ℝ)  : realification h 10 (28 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (28 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c29 (h : ℝ)  : realification h 10 (29 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (29 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c30 (h : ℝ)  : realification h 10 (30 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (30 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c31 (h : ℝ)  : realification h 10 (31 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (31 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c32 (h : ℝ)  : realification h 10 (32 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (32 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c33 (h : ℝ)  : realification h 10 (33 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (33 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c34 (h : ℝ)  : realification h 10 (34 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (34 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c35 (h : ℝ)  : realification h 10 (35 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (35 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c36 (h : ℝ)  : realification h 10 (36 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (36 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c37 (h : ℝ)  : realification h 10 (37 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (37 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c38 (h : ℝ)  : realification h 10 (38 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (38 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c39 (h : ℝ)  : realification h 10 (39 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (39 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c40 (h : ℝ)  : realification h 10 (40 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (40 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c41 (h : ℝ)  : realification h 10 (41 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (41 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c42 (h : ℝ)  : realification h 10 (42 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (42 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c43 (h : ℝ)  : realification h 10 (43 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (43 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c44 (h : ℝ)  : realification h 10 (44 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (44 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c45 (h : ℝ)  : realification h 10 (45 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (45 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c46 (h : ℝ)  : realification h 10 (46 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (46 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10_c47 (h : ℝ)  : realification h 10 (47 : Fin 48) =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) (47 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row10 (h : ℝ) (j : Fin (24+24)) : realification h 10 j =
    Fin.addCases (fun c => er10 h c) (fun c => -ei10 h c) j  := by
  fin_cases j
  · exact realification_row10_c0 h
  · exact realification_row10_c1 h
  · exact realification_row10_c2 h
  · exact realification_row10_c3 h
  · exact realification_row10_c4 h
  · exact realification_row10_c5 h
  · exact realification_row10_c6 h
  · exact realification_row10_c7 h
  · exact realification_row10_c8 h
  · exact realification_row10_c9 h
  · exact realification_row10_c10 h
  · exact realification_row10_c11 h
  · exact realification_row10_c12 h
  · exact realification_row10_c13 h
  · exact realification_row10_c14 h
  · exact realification_row10_c15 h
  · exact realification_row10_c16 h
  · exact realification_row10_c17 h
  · exact realification_row10_c18 h
  · exact realification_row10_c19 h
  · exact realification_row10_c20 h
  · exact realification_row10_c21 h
  · exact realification_row10_c22 h
  · exact realification_row10_c23 h
  · exact realification_row10_c24 h
  · exact realification_row10_c25 h
  · exact realification_row10_c26 h
  · exact realification_row10_c27 h
  · exact realification_row10_c28 h
  · exact realification_row10_c29 h
  · exact realification_row10_c30 h
  · exact realification_row10_c31 h
  · exact realification_row10_c32 h
  · exact realification_row10_c33 h
  · exact realification_row10_c34 h
  · exact realification_row10_c35 h
  · exact realification_row10_c36 h
  · exact realification_row10_c37 h
  · exact realification_row10_c38 h
  · exact realification_row10_c39 h
  · exact realification_row10_c40 h
  · exact realification_row10_c41 h
  · exact realification_row10_c42 h
  · exact realification_row10_c43 h
  · exact realification_row10_c44 h
  · exact realification_row10_c45 h
  · exact realification_row10_c46 h
  · exact realification_row10_c47 h

theorem cleared_row10_c0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (0 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (0 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (0 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (0 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (1 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (1 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (1 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (1 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (2 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (2 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (2 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (2 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (3 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (3 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (3 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (3 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (4 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (4 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (4 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (4 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (5 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (5 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (5 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (5 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (6 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (6 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (6 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (6 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (7 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (7 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (7 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (7 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (8 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (8 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (8 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (8 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (9 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (9 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (9 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (9 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (10 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (10 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (10 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (10 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (11 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (11 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (11 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (11 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (12 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (12 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (12 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (12 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (13 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (13 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (13 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (13 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (14 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (14 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (14 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (14 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (15 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (15 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (15 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (15 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (16 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (16 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (16 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (16 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (17 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (17 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (17 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (17 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (18 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (18 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (18 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (18 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (19 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (19 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (19 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (19 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (20 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (20 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (20 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (20 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (21 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (21 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (21 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (21 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (22 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (22 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (22 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (22 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (23 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (23 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (23 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (23 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (24 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (24 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (24 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (0 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (25 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (25 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (25 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (1 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (26 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (26 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (26 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (2 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (27 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (27 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (27 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (3 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (28 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (28 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (28 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (4 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (29 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (29 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (29 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (5 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (30 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (30 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (30 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (6 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (31 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (31 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (31 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (7 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (32 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (32 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (32 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (8 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (33 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (33 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (33 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (9 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (34 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (34 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (34 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (10 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (35 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (35 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (35 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (11 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (36 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (36 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (36 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (12 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (37 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (37 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (37 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (13 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (38 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (38 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (38 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (14 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (39 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (39 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (39 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (15 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (40 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (40 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (40 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (16 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (41 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (41 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (41 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (17 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (42 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (42 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (42 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (18 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (43 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (43 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (43 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (19 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (44 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (44 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (44 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (20 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (45 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (45 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (45 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (21 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (46 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (46 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (46 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (22 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10_c47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 10 (47 : Fin 48) = scale z * realification (2*z/(1+z^2)) 10 (47 : Fin 48) := by
  rw [q_row10, realification_row10]
  change qp10 z (47 : Fin 48) = scale z * -ei10 (2*z/(1+z^2)) (23 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp10, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (j : Fin (24+24)) :
    Q z 10 j = scale z * realification (2*z/(1+z^2)) 10 j := by
  fin_cases j
  · exact cleared_row10_c0 z hz0 hz1
  · exact cleared_row10_c1 z hz0 hz1
  · exact cleared_row10_c2 z hz0 hz1
  · exact cleared_row10_c3 z hz0 hz1
  · exact cleared_row10_c4 z hz0 hz1
  · exact cleared_row10_c5 z hz0 hz1
  · exact cleared_row10_c6 z hz0 hz1
  · exact cleared_row10_c7 z hz0 hz1
  · exact cleared_row10_c8 z hz0 hz1
  · exact cleared_row10_c9 z hz0 hz1
  · exact cleared_row10_c10 z hz0 hz1
  · exact cleared_row10_c11 z hz0 hz1
  · exact cleared_row10_c12 z hz0 hz1
  · exact cleared_row10_c13 z hz0 hz1
  · exact cleared_row10_c14 z hz0 hz1
  · exact cleared_row10_c15 z hz0 hz1
  · exact cleared_row10_c16 z hz0 hz1
  · exact cleared_row10_c17 z hz0 hz1
  · exact cleared_row10_c18 z hz0 hz1
  · exact cleared_row10_c19 z hz0 hz1
  · exact cleared_row10_c20 z hz0 hz1
  · exact cleared_row10_c21 z hz0 hz1
  · exact cleared_row10_c22 z hz0 hz1
  · exact cleared_row10_c23 z hz0 hz1
  · exact cleared_row10_c24 z hz0 hz1
  · exact cleared_row10_c25 z hz0 hz1
  · exact cleared_row10_c26 z hz0 hz1
  · exact cleared_row10_c27 z hz0 hz1
  · exact cleared_row10_c28 z hz0 hz1
  · exact cleared_row10_c29 z hz0 hz1
  · exact cleared_row10_c30 z hz0 hz1
  · exact cleared_row10_c31 z hz0 hz1
  · exact cleared_row10_c32 z hz0 hz1
  · exact cleared_row10_c33 z hz0 hz1
  · exact cleared_row10_c34 z hz0 hz1
  · exact cleared_row10_c35 z hz0 hz1
  · exact cleared_row10_c36 z hz0 hz1
  · exact cleared_row10_c37 z hz0 hz1
  · exact cleared_row10_c38 z hz0 hz1
  · exact cleared_row10_c39 z hz0 hz1
  · exact cleared_row10_c40 z hz0 hz1
  · exact cleared_row10_c41 z hz0 hz1
  · exact cleared_row10_c42 z hz0 hz1
  · exact cleared_row10_c43 z hz0 hz1
  · exact cleared_row10_c44 z hz0 hz1
  · exact cleared_row10_c45 z hz0 hz1
  · exact cleared_row10_c46 z hz0 hz1
  · exact cleared_row10_c47 z hz0 hz1

noncomputable def qp11 (z : ℝ) (j : Fin (24+24)) : ℝ := (if j = 4 then ((-3072) * z ^ 3 + (3072) * z ^ 5 + (6144) * z ^ 7 + (-6144) * z ^ 9 + (-3072) * z ^ 11 + (3072) * z ^ 13) else 0) + (if j = 11 then ((81) * z ^ 0 + (3372) * z ^ 2 + (15652) * z ^ 4 + (980) * z ^ 6 + (-40170) * z ^ 8 + (980) * z ^ 10 + (15652) * z ^ 12 + (3372) * z ^ 14 + (81) * z ^ 16) else 0) + (if j = 12 then ((-72) * z ^ 0 + (-864) * z ^ 2 + (2016) * z ^ 4 + (864) * z ^ 6 + (-3888) * z ^ 8 + (864) * z ^ 10 + (2016) * z ^ 12 + (-864) * z ^ 14 + (-72) * z ^ 16) else 0) + (if j = 19 then ((72) * z ^ 0 + (-576) * z ^ 2 + (5856) * z ^ 4 + (1088) * z ^ 6 + (-12880) * z ^ 8 + (1088) * z ^ 10 + (5856) * z ^ 12 + (-576) * z ^ 14 + (72) * z ^ 16) else 0) + (if j = 34 then ((-576) * z ^ 2 + (-384) * z ^ 4 + (2624) * z ^ 6 + (-3328) * z ^ 8 + (2624) * z ^ 10 + (-384) * z ^ 12 + (-576) * z ^ 14) else 0) + (if j = 44 then ((-1152) * z ^ 2 + (-5376) * z ^ 4 + (-896) * z ^ 6 + (14848) * z ^ 8 + (-896) * z ^ 10 + (-5376) * z ^ 12 + (-1152) * z ^ 14) else 0)

theorem q_embed11_c0 (z : ℝ)  : Q z 11 (0 : Fin 48) = B557.pev (if (0 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (0 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c1 (z : ℝ)  : Q z 11 (1 : Fin 48) = B557.pev (if (1 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (1 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c2 (z : ℝ)  : Q z 11 (2 : Fin 48) = B557.pev (if (2 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (2 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c3 (z : ℝ)  : Q z 11 (3 : Fin 48) = B557.pev (if (3 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (3 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c4 (z : ℝ)  : Q z 11 (4 : Fin 48) = B557.pev (if (4 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (4 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c5 (z : ℝ)  : Q z 11 (5 : Fin 48) = B557.pev (if (5 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (5 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c6 (z : ℝ)  : Q z 11 (6 : Fin 48) = B557.pev (if (6 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (6 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c7 (z : ℝ)  : Q z 11 (7 : Fin 48) = B557.pev (if (7 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (7 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c8 (z : ℝ)  : Q z 11 (8 : Fin 48) = B557.pev (if (8 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (8 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c9 (z : ℝ)  : Q z 11 (9 : Fin 48) = B557.pev (if (9 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (9 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c10 (z : ℝ)  : Q z 11 (10 : Fin 48) = B557.pev (if (10 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (10 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c11 (z : ℝ)  : Q z 11 (11 : Fin 48) = B557.pev (if (11 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (11 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c12 (z : ℝ)  : Q z 11 (12 : Fin 48) = B557.pev (if (12 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (12 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c13 (z : ℝ)  : Q z 11 (13 : Fin 48) = B557.pev (if (13 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (13 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c14 (z : ℝ)  : Q z 11 (14 : Fin 48) = B557.pev (if (14 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (14 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c15 (z : ℝ)  : Q z 11 (15 : Fin 48) = B557.pev (if (15 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (15 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c16 (z : ℝ)  : Q z 11 (16 : Fin 48) = B557.pev (if (16 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (16 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c17 (z : ℝ)  : Q z 11 (17 : Fin 48) = B557.pev (if (17 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (17 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c18 (z : ℝ)  : Q z 11 (18 : Fin 48) = B557.pev (if (18 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (18 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c19 (z : ℝ)  : Q z 11 (19 : Fin 48) = B557.pev (if (19 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (19 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c20 (z : ℝ)  : Q z 11 (20 : Fin 48) = B557.pev (if (20 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (20 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c21 (z : ℝ)  : Q z 11 (21 : Fin 48) = B557.pev (if (21 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (21 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c22 (z : ℝ)  : Q z 11 (22 : Fin 48) = B557.pev (if (22 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (22 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c23 (z : ℝ)  : Q z 11 (23 : Fin 48) = B557.pev (if (23 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (23 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c24 (z : ℝ)  : Q z 11 (24 : Fin 48) = B557.pev (if (24 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (24 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c25 (z : ℝ)  : Q z 11 (25 : Fin 48) = B557.pev (if (25 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (25 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c26 (z : ℝ)  : Q z 11 (26 : Fin 48) = B557.pev (if (26 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (26 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c27 (z : ℝ)  : Q z 11 (27 : Fin 48) = B557.pev (if (27 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (27 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c28 (z : ℝ)  : Q z 11 (28 : Fin 48) = B557.pev (if (28 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (28 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c29 (z : ℝ)  : Q z 11 (29 : Fin 48) = B557.pev (if (29 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (29 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c30 (z : ℝ)  : Q z 11 (30 : Fin 48) = B557.pev (if (30 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (30 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c31 (z : ℝ)  : Q z 11 (31 : Fin 48) = B557.pev (if (31 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (31 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c32 (z : ℝ)  : Q z 11 (32 : Fin 48) = B557.pev (if (32 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (32 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c33 (z : ℝ)  : Q z 11 (33 : Fin 48) = B557.pev (if (33 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (33 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c34 (z : ℝ)  : Q z 11 (34 : Fin 48) = B557.pev (if (34 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (34 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c35 (z : ℝ)  : Q z 11 (35 : Fin 48) = B557.pev (if (35 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (35 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c36 (z : ℝ)  : Q z 11 (36 : Fin 48) = B557.pev (if (36 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (36 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c37 (z : ℝ)  : Q z 11 (37 : Fin 48) = B557.pev (if (37 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (37 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c38 (z : ℝ)  : Q z 11 (38 : Fin 48) = B557.pev (if (38 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (38 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c39 (z : ℝ)  : Q z 11 (39 : Fin 48) = B557.pev (if (39 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (39 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c40 (z : ℝ)  : Q z 11 (40 : Fin 48) = B557.pev (if (40 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (40 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c41 (z : ℝ)  : Q z 11 (41 : Fin 48) = B557.pev (if (41 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (41 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c42 (z : ℝ)  : Q z 11 (42 : Fin 48) = B557.pev (if (42 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (42 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c43 (z : ℝ)  : Q z 11 (43 : Fin 48) = B557.pev (if (43 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (43 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c44 (z : ℝ)  : Q z 11 (44 : Fin 48) = B557.pev (if (44 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (44 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c45 (z : ℝ)  : Q z 11 (45 : Fin 48) = B557.pev (if (45 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (45 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c46 (z : ℝ)  : Q z 11 (46 : Fin 48) = B557.pev (if (46 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (46 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11_c47 (z : ℝ)  : Q z 11 (47 : Fin 48) = B557.pev (if (47 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (47 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed11 (z : ℝ) (j : Fin (24+24)) : Q z 11 j = B557.pev (if j.val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf j.val) else []) z  := by
  fin_cases j
  · exact q_embed11_c0 z
  · exact q_embed11_c1 z
  · exact q_embed11_c2 z
  · exact q_embed11_c3 z
  · exact q_embed11_c4 z
  · exact q_embed11_c5 z
  · exact q_embed11_c6 z
  · exact q_embed11_c7 z
  · exact q_embed11_c8 z
  · exact q_embed11_c9 z
  · exact q_embed11_c10 z
  · exact q_embed11_c11 z
  · exact q_embed11_c12 z
  · exact q_embed11_c13 z
  · exact q_embed11_c14 z
  · exact q_embed11_c15 z
  · exact q_embed11_c16 z
  · exact q_embed11_c17 z
  · exact q_embed11_c18 z
  · exact q_embed11_c19 z
  · exact q_embed11_c20 z
  · exact q_embed11_c21 z
  · exact q_embed11_c22 z
  · exact q_embed11_c23 z
  · exact q_embed11_c24 z
  · exact q_embed11_c25 z
  · exact q_embed11_c26 z
  · exact q_embed11_c27 z
  · exact q_embed11_c28 z
  · exact q_embed11_c29 z
  · exact q_embed11_c30 z
  · exact q_embed11_c31 z
  · exact q_embed11_c32 z
  · exact q_embed11_c33 z
  · exact q_embed11_c34 z
  · exact q_embed11_c35 z
  · exact q_embed11_c36 z
  · exact q_embed11_c37 z
  · exact q_embed11_c38 z
  · exact q_embed11_c39 z
  · exact q_embed11_c40 z
  · exact q_embed11_c41 z
  · exact q_embed11_c42 z
  · exact q_embed11_c43 z
  · exact q_embed11_c44 z
  · exact q_embed11_c45 z
  · exact q_embed11_c46 z
  · exact q_embed11_c47 z

theorem q_lists11 : ∀ j : Fin (24+24), (if j.val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 2 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf j.val) else []) = if j = 4 then [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] else if j = 11 then [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] else if j = 12 then [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] else if j = 19 then [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] else if j = 34 then [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] else if j = 44 then [0, 0, -1152, 0, -5376, 0, -896, 0, 14848, 0, -896, 0, -5376, 0, -1152, 0, 0] else if j.val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else [] := by
  decide +kernel

theorem q_row11_c0 (z : ℝ)  : Q z 11 (0 : Fin 48) = qp11 z (0 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c1 (z : ℝ)  : Q z 11 (1 : Fin 48) = qp11 z (1 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c2 (z : ℝ)  : Q z 11 (2 : Fin 48) = qp11 z (2 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c3 (z : ℝ)  : Q z 11 (3 : Fin 48) = qp11 z (3 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c4 (z : ℝ)  : Q z 11 (4 : Fin 48) = qp11 z (4 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c5 (z : ℝ)  : Q z 11 (5 : Fin 48) = qp11 z (5 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c6 (z : ℝ)  : Q z 11 (6 : Fin 48) = qp11 z (6 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c7 (z : ℝ)  : Q z 11 (7 : Fin 48) = qp11 z (7 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c8 (z : ℝ)  : Q z 11 (8 : Fin 48) = qp11 z (8 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c9 (z : ℝ)  : Q z 11 (9 : Fin 48) = qp11 z (9 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c10 (z : ℝ)  : Q z 11 (10 : Fin 48) = qp11 z (10 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c11 (z : ℝ)  : Q z 11 (11 : Fin 48) = qp11 z (11 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c12 (z : ℝ)  : Q z 11 (12 : Fin 48) = qp11 z (12 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c13 (z : ℝ)  : Q z 11 (13 : Fin 48) = qp11 z (13 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c14 (z : ℝ)  : Q z 11 (14 : Fin 48) = qp11 z (14 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c15 (z : ℝ)  : Q z 11 (15 : Fin 48) = qp11 z (15 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c16 (z : ℝ)  : Q z 11 (16 : Fin 48) = qp11 z (16 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c17 (z : ℝ)  : Q z 11 (17 : Fin 48) = qp11 z (17 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c18 (z : ℝ)  : Q z 11 (18 : Fin 48) = qp11 z (18 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c19 (z : ℝ)  : Q z 11 (19 : Fin 48) = qp11 z (19 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c20 (z : ℝ)  : Q z 11 (20 : Fin 48) = qp11 z (20 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c21 (z : ℝ)  : Q z 11 (21 : Fin 48) = qp11 z (21 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c22 (z : ℝ)  : Q z 11 (22 : Fin 48) = qp11 z (22 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c23 (z : ℝ)  : Q z 11 (23 : Fin 48) = qp11 z (23 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c24 (z : ℝ)  : Q z 11 (24 : Fin 48) = qp11 z (24 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c25 (z : ℝ)  : Q z 11 (25 : Fin 48) = qp11 z (25 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c26 (z : ℝ)  : Q z 11 (26 : Fin 48) = qp11 z (26 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c27 (z : ℝ)  : Q z 11 (27 : Fin 48) = qp11 z (27 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c28 (z : ℝ)  : Q z 11 (28 : Fin 48) = qp11 z (28 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c29 (z : ℝ)  : Q z 11 (29 : Fin 48) = qp11 z (29 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c30 (z : ℝ)  : Q z 11 (30 : Fin 48) = qp11 z (30 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c31 (z : ℝ)  : Q z 11 (31 : Fin 48) = qp11 z (31 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c32 (z : ℝ)  : Q z 11 (32 : Fin 48) = qp11 z (32 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c33 (z : ℝ)  : Q z 11 (33 : Fin 48) = qp11 z (33 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c34 (z : ℝ)  : Q z 11 (34 : Fin 48) = qp11 z (34 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c35 (z : ℝ)  : Q z 11 (35 : Fin 48) = qp11 z (35 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c36 (z : ℝ)  : Q z 11 (36 : Fin 48) = qp11 z (36 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c37 (z : ℝ)  : Q z 11 (37 : Fin 48) = qp11 z (37 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c38 (z : ℝ)  : Q z 11 (38 : Fin 48) = qp11 z (38 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c39 (z : ℝ)  : Q z 11 (39 : Fin 48) = qp11 z (39 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c40 (z : ℝ)  : Q z 11 (40 : Fin 48) = qp11 z (40 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c41 (z : ℝ)  : Q z 11 (41 : Fin 48) = qp11 z (41 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c42 (z : ℝ)  : Q z 11 (42 : Fin 48) = qp11 z (42 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c43 (z : ℝ)  : Q z 11 (43 : Fin 48) = qp11 z (43 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c44 (z : ℝ)  : Q z 11 (44 : Fin 48) = qp11 z (44 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c45 (z : ℝ)  : Q z 11 (45 : Fin 48) = qp11 z (45 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c46 (z : ℝ)  : Q z 11 (46 : Fin 48) = qp11 z (46 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11_c47 (z : ℝ)  : Q z 11 (47 : Fin 48) = qp11 z (47 : Fin 48)  := by
  rw [q_embed11, q_lists11]
  norm_num [qp11, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row11 (z : ℝ) (j : Fin (24+24)) : Q z 11 j = qp11 z j  := by
  fin_cases j
  · exact q_row11_c0 z
  · exact q_row11_c1 z
  · exact q_row11_c2 z
  · exact q_row11_c3 z
  · exact q_row11_c4 z
  · exact q_row11_c5 z
  · exact q_row11_c6 z
  · exact q_row11_c7 z
  · exact q_row11_c8 z
  · exact q_row11_c9 z
  · exact q_row11_c10 z
  · exact q_row11_c11 z
  · exact q_row11_c12 z
  · exact q_row11_c13 z
  · exact q_row11_c14 z
  · exact q_row11_c15 z
  · exact q_row11_c16 z
  · exact q_row11_c17 z
  · exact q_row11_c18 z
  · exact q_row11_c19 z
  · exact q_row11_c20 z
  · exact q_row11_c21 z
  · exact q_row11_c22 z
  · exact q_row11_c23 z
  · exact q_row11_c24 z
  · exact q_row11_c25 z
  · exact q_row11_c26 z
  · exact q_row11_c27 z
  · exact q_row11_c28 z
  · exact q_row11_c29 z
  · exact q_row11_c30 z
  · exact q_row11_c31 z
  · exact q_row11_c32 z
  · exact q_row11_c33 z
  · exact q_row11_c34 z
  · exact q_row11_c35 z
  · exact q_row11_c36 z
  · exact q_row11_c37 z
  · exact q_row11_c38 z
  · exact q_row11_c39 z
  · exact q_row11_c40 z
  · exact q_row11_c41 z
  · exact q_row11_c42 z
  · exact q_row11_c43 z
  · exact q_row11_c44 z
  · exact q_row11_c45 z
  · exact q_row11_c46 z
  · exact q_row11_c47 z

theorem castLT11 (hh : (11 : Fin (24+24)).val < 24) :
    (Fin.castLT (11 : Fin (24+24)) hh : Fin 24) = 11 := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]
theorem subNat35 (hh : 24 ≤ (35 : Fin (24+24)).val) :
    Fin.subNat 24 (35 : Fin (24+24)) hh = (11 : Fin 24) := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]

theorem realification_row11_c0 (h : ℝ)  : realification h 11 (0 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (0 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c1 (h : ℝ)  : realification h 11 (1 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (1 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c2 (h : ℝ)  : realification h 11 (2 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (2 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c3 (h : ℝ)  : realification h 11 (3 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (3 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c4 (h : ℝ)  : realification h 11 (4 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (4 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c5 (h : ℝ)  : realification h 11 (5 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (5 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c6 (h : ℝ)  : realification h 11 (6 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (6 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c7 (h : ℝ)  : realification h 11 (7 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (7 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c8 (h : ℝ)  : realification h 11 (8 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (8 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c9 (h : ℝ)  : realification h 11 (9 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (9 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c10 (h : ℝ)  : realification h 11 (10 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (10 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c11 (h : ℝ)  : realification h 11 (11 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (11 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c12 (h : ℝ)  : realification h 11 (12 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (12 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c13 (h : ℝ)  : realification h 11 (13 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (13 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c14 (h : ℝ)  : realification h 11 (14 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (14 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c15 (h : ℝ)  : realification h 11 (15 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (15 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c16 (h : ℝ)  : realification h 11 (16 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (16 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c17 (h : ℝ)  : realification h 11 (17 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (17 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c18 (h : ℝ)  : realification h 11 (18 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (18 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c19 (h : ℝ)  : realification h 11 (19 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (19 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c20 (h : ℝ)  : realification h 11 (20 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (20 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c21 (h : ℝ)  : realification h 11 (21 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (21 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c22 (h : ℝ)  : realification h 11 (22 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (22 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c23 (h : ℝ)  : realification h 11 (23 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (23 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c24 (h : ℝ)  : realification h 11 (24 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (24 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c25 (h : ℝ)  : realification h 11 (25 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (25 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c26 (h : ℝ)  : realification h 11 (26 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (26 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c27 (h : ℝ)  : realification h 11 (27 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (27 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c28 (h : ℝ)  : realification h 11 (28 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (28 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c29 (h : ℝ)  : realification h 11 (29 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (29 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c30 (h : ℝ)  : realification h 11 (30 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (30 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c31 (h : ℝ)  : realification h 11 (31 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (31 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c32 (h : ℝ)  : realification h 11 (32 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (32 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c33 (h : ℝ)  : realification h 11 (33 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (33 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c34 (h : ℝ)  : realification h 11 (34 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (34 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c35 (h : ℝ)  : realification h 11 (35 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (35 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c36 (h : ℝ)  : realification h 11 (36 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (36 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c37 (h : ℝ)  : realification h 11 (37 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (37 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c38 (h : ℝ)  : realification h 11 (38 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (38 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c39 (h : ℝ)  : realification h 11 (39 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (39 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c40 (h : ℝ)  : realification h 11 (40 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (40 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c41 (h : ℝ)  : realification h 11 (41 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (41 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c42 (h : ℝ)  : realification h 11 (42 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (42 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c43 (h : ℝ)  : realification h 11 (43 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (43 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c44 (h : ℝ)  : realification h 11 (44 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (44 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c45 (h : ℝ)  : realification h 11 (45 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (45 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c46 (h : ℝ)  : realification h 11 (46 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (46 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11_c47 (h : ℝ)  : realification h 11 (47 : Fin 48) =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) (47 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row11 (h : ℝ) (j : Fin (24+24)) : realification h 11 j =
    Fin.addCases (fun c => er11 h c) (fun c => -ei11 h c) j  := by
  fin_cases j
  · exact realification_row11_c0 h
  · exact realification_row11_c1 h
  · exact realification_row11_c2 h
  · exact realification_row11_c3 h
  · exact realification_row11_c4 h
  · exact realification_row11_c5 h
  · exact realification_row11_c6 h
  · exact realification_row11_c7 h
  · exact realification_row11_c8 h
  · exact realification_row11_c9 h
  · exact realification_row11_c10 h
  · exact realification_row11_c11 h
  · exact realification_row11_c12 h
  · exact realification_row11_c13 h
  · exact realification_row11_c14 h
  · exact realification_row11_c15 h
  · exact realification_row11_c16 h
  · exact realification_row11_c17 h
  · exact realification_row11_c18 h
  · exact realification_row11_c19 h
  · exact realification_row11_c20 h
  · exact realification_row11_c21 h
  · exact realification_row11_c22 h
  · exact realification_row11_c23 h
  · exact realification_row11_c24 h
  · exact realification_row11_c25 h
  · exact realification_row11_c26 h
  · exact realification_row11_c27 h
  · exact realification_row11_c28 h
  · exact realification_row11_c29 h
  · exact realification_row11_c30 h
  · exact realification_row11_c31 h
  · exact realification_row11_c32 h
  · exact realification_row11_c33 h
  · exact realification_row11_c34 h
  · exact realification_row11_c35 h
  · exact realification_row11_c36 h
  · exact realification_row11_c37 h
  · exact realification_row11_c38 h
  · exact realification_row11_c39 h
  · exact realification_row11_c40 h
  · exact realification_row11_c41 h
  · exact realification_row11_c42 h
  · exact realification_row11_c43 h
  · exact realification_row11_c44 h
  · exact realification_row11_c45 h
  · exact realification_row11_c46 h
  · exact realification_row11_c47 h

theorem cleared_row11_c0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (0 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (0 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (0 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (0 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (1 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (1 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (1 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (1 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (2 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (2 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (2 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (2 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (3 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (3 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (3 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (3 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (4 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (4 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (4 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (4 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (5 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (5 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (5 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (5 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (6 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (6 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (6 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (6 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (7 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (7 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (7 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (7 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (8 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (8 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (8 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (8 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (9 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (9 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (9 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (9 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (10 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (10 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (10 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (10 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (11 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (11 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (11 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (11 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (12 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (12 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (12 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (12 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (13 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (13 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (13 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (13 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (14 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (14 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (14 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (14 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (15 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (15 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (15 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (15 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (16 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (16 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (16 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (16 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (17 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (17 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (17 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (17 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (18 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (18 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (18 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (18 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (19 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (19 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (19 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (19 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (20 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (20 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (20 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (20 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (21 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (21 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (21 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (21 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (22 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (22 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (22 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (22 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (23 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (23 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (23 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (23 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (24 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (24 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (24 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (0 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (25 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (25 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (25 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (1 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (26 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (26 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (26 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (2 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (27 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (27 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (27 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (3 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (28 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (28 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (28 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (4 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (29 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (29 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (29 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (5 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (30 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (30 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (30 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (6 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (31 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (31 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (31 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (7 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (32 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (32 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (32 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (8 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (33 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (33 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (33 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (9 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (34 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (34 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (34 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (10 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (35 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (35 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (35 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (11 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (36 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (36 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (36 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (12 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (37 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (37 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (37 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (13 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (38 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (38 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (38 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (14 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (39 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (39 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (39 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (15 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (40 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (40 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (40 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (16 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (41 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (41 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (41 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (17 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (42 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (42 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (42 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (18 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (43 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (43 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (43 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (19 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (44 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (44 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (44 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (20 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (45 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (45 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (45 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (21 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (46 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (46 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (46 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (22 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11_c47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 11 (47 : Fin 48) = scale z * realification (2*z/(1+z^2)) 11 (47 : Fin 48) := by
  rw [q_row11, realification_row11]
  change qp11 z (47 : Fin 48) = scale z * -ei11 (2*z/(1+z^2)) (23 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp11, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (j : Fin (24+24)) :
    Q z 11 j = scale z * realification (2*z/(1+z^2)) 11 j := by
  fin_cases j
  · exact cleared_row11_c0 z hz0 hz1
  · exact cleared_row11_c1 z hz0 hz1
  · exact cleared_row11_c2 z hz0 hz1
  · exact cleared_row11_c3 z hz0 hz1
  · exact cleared_row11_c4 z hz0 hz1
  · exact cleared_row11_c5 z hz0 hz1
  · exact cleared_row11_c6 z hz0 hz1
  · exact cleared_row11_c7 z hz0 hz1
  · exact cleared_row11_c8 z hz0 hz1
  · exact cleared_row11_c9 z hz0 hz1
  · exact cleared_row11_c10 z hz0 hz1
  · exact cleared_row11_c11 z hz0 hz1
  · exact cleared_row11_c12 z hz0 hz1
  · exact cleared_row11_c13 z hz0 hz1
  · exact cleared_row11_c14 z hz0 hz1
  · exact cleared_row11_c15 z hz0 hz1
  · exact cleared_row11_c16 z hz0 hz1
  · exact cleared_row11_c17 z hz0 hz1
  · exact cleared_row11_c18 z hz0 hz1
  · exact cleared_row11_c19 z hz0 hz1
  · exact cleared_row11_c20 z hz0 hz1
  · exact cleared_row11_c21 z hz0 hz1
  · exact cleared_row11_c22 z hz0 hz1
  · exact cleared_row11_c23 z hz0 hz1
  · exact cleared_row11_c24 z hz0 hz1
  · exact cleared_row11_c25 z hz0 hz1
  · exact cleared_row11_c26 z hz0 hz1
  · exact cleared_row11_c27 z hz0 hz1
  · exact cleared_row11_c28 z hz0 hz1
  · exact cleared_row11_c29 z hz0 hz1
  · exact cleared_row11_c30 z hz0 hz1
  · exact cleared_row11_c31 z hz0 hz1
  · exact cleared_row11_c32 z hz0 hz1
  · exact cleared_row11_c33 z hz0 hz1
  · exact cleared_row11_c34 z hz0 hz1
  · exact cleared_row11_c35 z hz0 hz1
  · exact cleared_row11_c36 z hz0 hz1
  · exact cleared_row11_c37 z hz0 hz1
  · exact cleared_row11_c38 z hz0 hz1
  · exact cleared_row11_c39 z hz0 hz1
  · exact cleared_row11_c40 z hz0 hz1
  · exact cleared_row11_c41 z hz0 hz1
  · exact cleared_row11_c42 z hz0 hz1
  · exact cleared_row11_c43 z hz0 hz1
  · exact cleared_row11_c44 z hz0 hz1
  · exact cleared_row11_c45 z hz0 hz1
  · exact cleared_row11_c46 z hz0 hz1
  · exact cleared_row11_c47 z hz0 hz1

noncomputable def qp34 (z : ℝ) (j : Fin (24+24)) : ℝ := (if j = 11 then ((-576) * z ^ 2 + (-384) * z ^ 4 + (2624) * z ^ 6 + (-3328) * z ^ 8 + (2624) * z ^ 10 + (-384) * z ^ 12 + (-576) * z ^ 14) else 0) + (if j = 19 then ((1152) * z ^ 2 + (5376) * z ^ 4 + (896) * z ^ 6 + (-14848) * z ^ 8 + (896) * z ^ 10 + (5376) * z ^ 12 + (1152) * z ^ 14) else 0) + (if j = 29 then ((3072) * z ^ 3 + (-3072) * z ^ 5 + (-6144) * z ^ 7 + (6144) * z ^ 9 + (3072) * z ^ 11 + (-3072) * z ^ 13) else 0) + (if j = 34 then ((81) * z ^ 0 + (3372) * z ^ 2 + (15652) * z ^ 4 + (980) * z ^ 6 + (-40170) * z ^ 8 + (980) * z ^ 10 + (15652) * z ^ 12 + (3372) * z ^ 14 + (81) * z ^ 16) else 0) + (if j = 39 then ((72) * z ^ 0 + (864) * z ^ 2 + (-2016) * z ^ 4 + (-864) * z ^ 6 + (3888) * z ^ 8 + (-864) * z ^ 10 + (-2016) * z ^ 12 + (864) * z ^ 14 + (72) * z ^ 16) else 0) + (if j = 44 then ((-72) * z ^ 0 + (576) * z ^ 2 + (-5856) * z ^ 4 + (-1088) * z ^ 6 + (12880) * z ^ 8 + (-1088) * z ^ 10 + (-5856) * z ^ 12 + (576) * z ^ 14 + (-72) * z ^ 16) else 0)

theorem q_embed34_c0 (z : ℝ)  : Q z 34 (0 : Fin 48) = B557.pev (if (0 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (0 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c1 (z : ℝ)  : Q z 34 (1 : Fin 48) = B557.pev (if (1 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (1 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c2 (z : ℝ)  : Q z 34 (2 : Fin 48) = B557.pev (if (2 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (2 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c3 (z : ℝ)  : Q z 34 (3 : Fin 48) = B557.pev (if (3 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (3 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c4 (z : ℝ)  : Q z 34 (4 : Fin 48) = B557.pev (if (4 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (4 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c5 (z : ℝ)  : Q z 34 (5 : Fin 48) = B557.pev (if (5 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (5 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c6 (z : ℝ)  : Q z 34 (6 : Fin 48) = B557.pev (if (6 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (6 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c7 (z : ℝ)  : Q z 34 (7 : Fin 48) = B557.pev (if (7 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (7 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c8 (z : ℝ)  : Q z 34 (8 : Fin 48) = B557.pev (if (8 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (8 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c9 (z : ℝ)  : Q z 34 (9 : Fin 48) = B557.pev (if (9 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (9 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c10 (z : ℝ)  : Q z 34 (10 : Fin 48) = B557.pev (if (10 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (10 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c11 (z : ℝ)  : Q z 34 (11 : Fin 48) = B557.pev (if (11 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (11 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c12 (z : ℝ)  : Q z 34 (12 : Fin 48) = B557.pev (if (12 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (12 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c13 (z : ℝ)  : Q z 34 (13 : Fin 48) = B557.pev (if (13 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (13 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c14 (z : ℝ)  : Q z 34 (14 : Fin 48) = B557.pev (if (14 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (14 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c15 (z : ℝ)  : Q z 34 (15 : Fin 48) = B557.pev (if (15 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (15 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c16 (z : ℝ)  : Q z 34 (16 : Fin 48) = B557.pev (if (16 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (16 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c17 (z : ℝ)  : Q z 34 (17 : Fin 48) = B557.pev (if (17 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (17 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c18 (z : ℝ)  : Q z 34 (18 : Fin 48) = B557.pev (if (18 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (18 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c19 (z : ℝ)  : Q z 34 (19 : Fin 48) = B557.pev (if (19 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (19 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c20 (z : ℝ)  : Q z 34 (20 : Fin 48) = B557.pev (if (20 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (20 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c21 (z : ℝ)  : Q z 34 (21 : Fin 48) = B557.pev (if (21 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (21 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c22 (z : ℝ)  : Q z 34 (22 : Fin 48) = B557.pev (if (22 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (22 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c23 (z : ℝ)  : Q z 34 (23 : Fin 48) = B557.pev (if (23 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (23 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c24 (z : ℝ)  : Q z 34 (24 : Fin 48) = B557.pev (if (24 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (24 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c25 (z : ℝ)  : Q z 34 (25 : Fin 48) = B557.pev (if (25 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (25 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c26 (z : ℝ)  : Q z 34 (26 : Fin 48) = B557.pev (if (26 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (26 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c27 (z : ℝ)  : Q z 34 (27 : Fin 48) = B557.pev (if (27 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (27 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c28 (z : ℝ)  : Q z 34 (28 : Fin 48) = B557.pev (if (28 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (28 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c29 (z : ℝ)  : Q z 34 (29 : Fin 48) = B557.pev (if (29 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (29 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c30 (z : ℝ)  : Q z 34 (30 : Fin 48) = B557.pev (if (30 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (30 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c31 (z : ℝ)  : Q z 34 (31 : Fin 48) = B557.pev (if (31 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (31 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c32 (z : ℝ)  : Q z 34 (32 : Fin 48) = B557.pev (if (32 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (32 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c33 (z : ℝ)  : Q z 34 (33 : Fin 48) = B557.pev (if (33 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (33 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c34 (z : ℝ)  : Q z 34 (34 : Fin 48) = B557.pev (if (34 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (34 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c35 (z : ℝ)  : Q z 34 (35 : Fin 48) = B557.pev (if (35 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (35 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c36 (z : ℝ)  : Q z 34 (36 : Fin 48) = B557.pev (if (36 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (36 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c37 (z : ℝ)  : Q z 34 (37 : Fin 48) = B557.pev (if (37 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (37 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c38 (z : ℝ)  : Q z 34 (38 : Fin 48) = B557.pev (if (38 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (38 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c39 (z : ℝ)  : Q z 34 (39 : Fin 48) = B557.pev (if (39 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (39 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c40 (z : ℝ)  : Q z 34 (40 : Fin 48) = B557.pev (if (40 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (40 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c41 (z : ℝ)  : Q z 34 (41 : Fin 48) = B557.pev (if (41 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (41 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c42 (z : ℝ)  : Q z 34 (42 : Fin 48) = B557.pev (if (42 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (42 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c43 (z : ℝ)  : Q z 34 (43 : Fin 48) = B557.pev (if (43 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (43 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c44 (z : ℝ)  : Q z 34 (44 : Fin 48) = B557.pev (if (44 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (44 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c45 (z : ℝ)  : Q z 34 (45 : Fin 48) = B557.pev (if (45 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (45 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c46 (z : ℝ)  : Q z 34 (46 : Fin 48) = B557.pev (if (46 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (46 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34_c47 (z : ℝ)  : Q z 34 (47 : Fin 48) = B557.pev (if (47 : Fin 48).val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf (47 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed34 (z : ℝ) (j : Fin (24+24)) : Q z 34 j = B557.pev (if j.val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf j.val) else []) z  := by
  fin_cases j
  · exact q_embed34_c0 z
  · exact q_embed34_c1 z
  · exact q_embed34_c2 z
  · exact q_embed34_c3 z
  · exact q_embed34_c4 z
  · exact q_embed34_c5 z
  · exact q_embed34_c6 z
  · exact q_embed34_c7 z
  · exact q_embed34_c8 z
  · exact q_embed34_c9 z
  · exact q_embed34_c10 z
  · exact q_embed34_c11 z
  · exact q_embed34_c12 z
  · exact q_embed34_c13 z
  · exact q_embed34_c14 z
  · exact q_embed34_c15 z
  · exact q_embed34_c16 z
  · exact q_embed34_c17 z
  · exact q_embed34_c18 z
  · exact q_embed34_c19 z
  · exact q_embed34_c20 z
  · exact q_embed34_c21 z
  · exact q_embed34_c22 z
  · exact q_embed34_c23 z
  · exact q_embed34_c24 z
  · exact q_embed34_c25 z
  · exact q_embed34_c26 z
  · exact q_embed34_c27 z
  · exact q_embed34_c28 z
  · exact q_embed34_c29 z
  · exact q_embed34_c30 z
  · exact q_embed34_c31 z
  · exact q_embed34_c32 z
  · exact q_embed34_c33 z
  · exact q_embed34_c34 z
  · exact q_embed34_c35 z
  · exact q_embed34_c36 z
  · exact q_embed34_c37 z
  · exact q_embed34_c38 z
  · exact q_embed34_c39 z
  · exact q_embed34_c40 z
  · exact q_embed34_c41 z
  · exact q_embed34_c42 z
  · exact q_embed34_c43 z
  · exact q_embed34_c44 z
  · exact q_embed34_c45 z
  · exact q_embed34_c46 z
  · exact q_embed34_c47 z

theorem q_lists34 : ∀ j : Fin (24+24), (if j.val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then B557.pget B074.Q_n3g2 7 (([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ).idxOf j.val) else []) = if j = 11 then [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] else if j = 19 then [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] else if j = 29 then [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] else if j = 34 then [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] else if j = 39 then [72, 0, 864, 0, -2016, 0, -864, 0, 3888, 0, -864, 0, -2016, 0, 864, 0, 72] else if j = 44 then [-72, 0, 576, 0, -5856, 0, -1088, 0, 12880, 0, -1088, 0, -5856, 0, 576, 0, -72] else if j.val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else [] := by
  decide +kernel

theorem q_row34_c0 (z : ℝ)  : Q z 34 (0 : Fin 48) = qp34 z (0 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c1 (z : ℝ)  : Q z 34 (1 : Fin 48) = qp34 z (1 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c2 (z : ℝ)  : Q z 34 (2 : Fin 48) = qp34 z (2 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c3 (z : ℝ)  : Q z 34 (3 : Fin 48) = qp34 z (3 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c4 (z : ℝ)  : Q z 34 (4 : Fin 48) = qp34 z (4 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c5 (z : ℝ)  : Q z 34 (5 : Fin 48) = qp34 z (5 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c6 (z : ℝ)  : Q z 34 (6 : Fin 48) = qp34 z (6 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c7 (z : ℝ)  : Q z 34 (7 : Fin 48) = qp34 z (7 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c8 (z : ℝ)  : Q z 34 (8 : Fin 48) = qp34 z (8 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c9 (z : ℝ)  : Q z 34 (9 : Fin 48) = qp34 z (9 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c10 (z : ℝ)  : Q z 34 (10 : Fin 48) = qp34 z (10 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c11 (z : ℝ)  : Q z 34 (11 : Fin 48) = qp34 z (11 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c12 (z : ℝ)  : Q z 34 (12 : Fin 48) = qp34 z (12 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c13 (z : ℝ)  : Q z 34 (13 : Fin 48) = qp34 z (13 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c14 (z : ℝ)  : Q z 34 (14 : Fin 48) = qp34 z (14 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c15 (z : ℝ)  : Q z 34 (15 : Fin 48) = qp34 z (15 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c16 (z : ℝ)  : Q z 34 (16 : Fin 48) = qp34 z (16 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c17 (z : ℝ)  : Q z 34 (17 : Fin 48) = qp34 z (17 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c18 (z : ℝ)  : Q z 34 (18 : Fin 48) = qp34 z (18 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c19 (z : ℝ)  : Q z 34 (19 : Fin 48) = qp34 z (19 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c20 (z : ℝ)  : Q z 34 (20 : Fin 48) = qp34 z (20 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c21 (z : ℝ)  : Q z 34 (21 : Fin 48) = qp34 z (21 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c22 (z : ℝ)  : Q z 34 (22 : Fin 48) = qp34 z (22 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c23 (z : ℝ)  : Q z 34 (23 : Fin 48) = qp34 z (23 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c24 (z : ℝ)  : Q z 34 (24 : Fin 48) = qp34 z (24 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c25 (z : ℝ)  : Q z 34 (25 : Fin 48) = qp34 z (25 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c26 (z : ℝ)  : Q z 34 (26 : Fin 48) = qp34 z (26 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c27 (z : ℝ)  : Q z 34 (27 : Fin 48) = qp34 z (27 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c28 (z : ℝ)  : Q z 34 (28 : Fin 48) = qp34 z (28 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c29 (z : ℝ)  : Q z 34 (29 : Fin 48) = qp34 z (29 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c30 (z : ℝ)  : Q z 34 (30 : Fin 48) = qp34 z (30 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c31 (z : ℝ)  : Q z 34 (31 : Fin 48) = qp34 z (31 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c32 (z : ℝ)  : Q z 34 (32 : Fin 48) = qp34 z (32 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c33 (z : ℝ)  : Q z 34 (33 : Fin 48) = qp34 z (33 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c34 (z : ℝ)  : Q z 34 (34 : Fin 48) = qp34 z (34 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c35 (z : ℝ)  : Q z 34 (35 : Fin 48) = qp34 z (35 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c36 (z : ℝ)  : Q z 34 (36 : Fin 48) = qp34 z (36 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c37 (z : ℝ)  : Q z 34 (37 : Fin 48) = qp34 z (37 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c38 (z : ℝ)  : Q z 34 (38 : Fin 48) = qp34 z (38 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c39 (z : ℝ)  : Q z 34 (39 : Fin 48) = qp34 z (39 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c40 (z : ℝ)  : Q z 34 (40 : Fin 48) = qp34 z (40 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c41 (z : ℝ)  : Q z 34 (41 : Fin 48) = qp34 z (41 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c42 (z : ℝ)  : Q z 34 (42 : Fin 48) = qp34 z (42 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c43 (z : ℝ)  : Q z 34 (43 : Fin 48) = qp34 z (43 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c44 (z : ℝ)  : Q z 34 (44 : Fin 48) = qp34 z (44 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c45 (z : ℝ)  : Q z 34 (45 : Fin 48) = qp34 z (45 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c46 (z : ℝ)  : Q z 34 (46 : Fin 48) = qp34 z (46 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34_c47 (z : ℝ)  : Q z 34 (47 : Fin 48) = qp34 z (47 : Fin 48)  := by
  rw [q_embed34, q_lists34]
  norm_num [qp34, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row34 (z : ℝ) (j : Fin (24+24)) : Q z 34 j = qp34 z j  := by
  fin_cases j
  · exact q_row34_c0 z
  · exact q_row34_c1 z
  · exact q_row34_c2 z
  · exact q_row34_c3 z
  · exact q_row34_c4 z
  · exact q_row34_c5 z
  · exact q_row34_c6 z
  · exact q_row34_c7 z
  · exact q_row34_c8 z
  · exact q_row34_c9 z
  · exact q_row34_c10 z
  · exact q_row34_c11 z
  · exact q_row34_c12 z
  · exact q_row34_c13 z
  · exact q_row34_c14 z
  · exact q_row34_c15 z
  · exact q_row34_c16 z
  · exact q_row34_c17 z
  · exact q_row34_c18 z
  · exact q_row34_c19 z
  · exact q_row34_c20 z
  · exact q_row34_c21 z
  · exact q_row34_c22 z
  · exact q_row34_c23 z
  · exact q_row34_c24 z
  · exact q_row34_c25 z
  · exact q_row34_c26 z
  · exact q_row34_c27 z
  · exact q_row34_c28 z
  · exact q_row34_c29 z
  · exact q_row34_c30 z
  · exact q_row34_c31 z
  · exact q_row34_c32 z
  · exact q_row34_c33 z
  · exact q_row34_c34 z
  · exact q_row34_c35 z
  · exact q_row34_c36 z
  · exact q_row34_c37 z
  · exact q_row34_c38 z
  · exact q_row34_c39 z
  · exact q_row34_c40 z
  · exact q_row34_c41 z
  · exact q_row34_c42 z
  · exact q_row34_c43 z
  · exact q_row34_c44 z
  · exact q_row34_c45 z
  · exact q_row34_c46 z
  · exact q_row34_c47 z



theorem realification_row34_c0 (h : ℝ)  : realification h 34 (0 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (0 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c1 (h : ℝ)  : realification h 34 (1 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (1 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c2 (h : ℝ)  : realification h 34 (2 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (2 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c3 (h : ℝ)  : realification h 34 (3 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (3 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c4 (h : ℝ)  : realification h 34 (4 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (4 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c5 (h : ℝ)  : realification h 34 (5 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (5 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c6 (h : ℝ)  : realification h 34 (6 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (6 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c7 (h : ℝ)  : realification h 34 (7 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (7 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c8 (h : ℝ)  : realification h 34 (8 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (8 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c9 (h : ℝ)  : realification h 34 (9 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (9 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c10 (h : ℝ)  : realification h 34 (10 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (10 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c11 (h : ℝ)  : realification h 34 (11 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (11 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c12 (h : ℝ)  : realification h 34 (12 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (12 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c13 (h : ℝ)  : realification h 34 (13 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (13 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c14 (h : ℝ)  : realification h 34 (14 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (14 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c15 (h : ℝ)  : realification h 34 (15 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (15 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c16 (h : ℝ)  : realification h 34 (16 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (16 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c17 (h : ℝ)  : realification h 34 (17 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (17 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c18 (h : ℝ)  : realification h 34 (18 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (18 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c19 (h : ℝ)  : realification h 34 (19 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (19 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c20 (h : ℝ)  : realification h 34 (20 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (20 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c21 (h : ℝ)  : realification h 34 (21 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (21 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c22 (h : ℝ)  : realification h 34 (22 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (22 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c23 (h : ℝ)  : realification h 34 (23 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (23 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c24 (h : ℝ)  : realification h 34 (24 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (24 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c25 (h : ℝ)  : realification h 34 (25 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (25 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c26 (h : ℝ)  : realification h 34 (26 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (26 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c27 (h : ℝ)  : realification h 34 (27 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (27 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c28 (h : ℝ)  : realification h 34 (28 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (28 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c29 (h : ℝ)  : realification h 34 (29 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (29 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c30 (h : ℝ)  : realification h 34 (30 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (30 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c31 (h : ℝ)  : realification h 34 (31 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (31 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c32 (h : ℝ)  : realification h 34 (32 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (32 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c33 (h : ℝ)  : realification h 34 (33 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (33 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c34 (h : ℝ)  : realification h 34 (34 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (34 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c35 (h : ℝ)  : realification h 34 (35 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (35 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c36 (h : ℝ)  : realification h 34 (36 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (36 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c37 (h : ℝ)  : realification h 34 (37 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (37 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c38 (h : ℝ)  : realification h 34 (38 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (38 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c39 (h : ℝ)  : realification h 34 (39 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (39 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c40 (h : ℝ)  : realification h 34 (40 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (40 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c41 (h : ℝ)  : realification h 34 (41 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (41 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c42 (h : ℝ)  : realification h 34 (42 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (42 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c43 (h : ℝ)  : realification h 34 (43 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (43 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c44 (h : ℝ)  : realification h 34 (44 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (44 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c45 (h : ℝ)  : realification h 34 (45 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (45 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c46 (h : ℝ)  : realification h 34 (46 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (46 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34_c47 (h : ℝ)  : realification h 34 (47 : Fin 48) =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) (47 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT10, subNat34, residual_row10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row34 (h : ℝ) (j : Fin (24+24)) : realification h 34 j =
    Fin.addCases (fun c => ei10 h c) (fun c => er10 h c) j  := by
  fin_cases j
  · exact realification_row34_c0 h
  · exact realification_row34_c1 h
  · exact realification_row34_c2 h
  · exact realification_row34_c3 h
  · exact realification_row34_c4 h
  · exact realification_row34_c5 h
  · exact realification_row34_c6 h
  · exact realification_row34_c7 h
  · exact realification_row34_c8 h
  · exact realification_row34_c9 h
  · exact realification_row34_c10 h
  · exact realification_row34_c11 h
  · exact realification_row34_c12 h
  · exact realification_row34_c13 h
  · exact realification_row34_c14 h
  · exact realification_row34_c15 h
  · exact realification_row34_c16 h
  · exact realification_row34_c17 h
  · exact realification_row34_c18 h
  · exact realification_row34_c19 h
  · exact realification_row34_c20 h
  · exact realification_row34_c21 h
  · exact realification_row34_c22 h
  · exact realification_row34_c23 h
  · exact realification_row34_c24 h
  · exact realification_row34_c25 h
  · exact realification_row34_c26 h
  · exact realification_row34_c27 h
  · exact realification_row34_c28 h
  · exact realification_row34_c29 h
  · exact realification_row34_c30 h
  · exact realification_row34_c31 h
  · exact realification_row34_c32 h
  · exact realification_row34_c33 h
  · exact realification_row34_c34 h
  · exact realification_row34_c35 h
  · exact realification_row34_c36 h
  · exact realification_row34_c37 h
  · exact realification_row34_c38 h
  · exact realification_row34_c39 h
  · exact realification_row34_c40 h
  · exact realification_row34_c41 h
  · exact realification_row34_c42 h
  · exact realification_row34_c43 h
  · exact realification_row34_c44 h
  · exact realification_row34_c45 h
  · exact realification_row34_c46 h
  · exact realification_row34_c47 h

theorem cleared_row34_c0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (0 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (0 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (0 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (0 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (1 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (1 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (1 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (1 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (2 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (2 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (2 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (2 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (3 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (3 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (3 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (3 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (4 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (4 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (4 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (4 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (5 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (5 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (5 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (5 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (6 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (6 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (6 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (6 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (7 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (7 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (7 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (7 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (8 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (8 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (8 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (8 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (9 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (9 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (9 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (9 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (10 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (10 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (10 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (10 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (11 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (11 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (11 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (11 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (12 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (12 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (12 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (12 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (13 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (13 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (13 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (13 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (14 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (14 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (14 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (14 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (15 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (15 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (15 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (15 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (16 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (16 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (16 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (16 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (17 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (17 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (17 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (17 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (18 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (18 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (18 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (18 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (19 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (19 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (19 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (19 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (20 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (20 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (20 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (20 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (21 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (21 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (21 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (21 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (22 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (22 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (22 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (22 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (23 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (23 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (23 : Fin 48) = scale z * ei10 (2*z/(1+z^2)) (23 : Fin 24)
  simp only [mul_neg, clear_im10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (24 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (24 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (24 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (0 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (25 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (25 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (25 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (1 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (26 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (26 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (26 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (2 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (27 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (27 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (27 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (3 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (28 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (28 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (28 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (4 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (29 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (29 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (29 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (5 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (30 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (30 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (30 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (6 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (31 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (31 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (31 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (7 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (32 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (32 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (32 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (8 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (33 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (33 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (33 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (9 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (34 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (34 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (34 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (10 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (35 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (35 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (35 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (11 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (36 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (36 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (36 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (12 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (37 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (37 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (37 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (13 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (38 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (38 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (38 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (14 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (39 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (39 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (39 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (15 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (40 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (40 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (40 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (16 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (41 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (41 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (41 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (17 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (42 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (42 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (42 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (18 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (43 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (43 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (43 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (19 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (44 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (44 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (44 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (20 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (45 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (45 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (45 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (21 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (46 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (46 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (46 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (22 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34_c47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 34 (47 : Fin 48) = scale z * realification (2*z/(1+z^2)) 34 (47 : Fin 48) := by
  rw [q_row34, realification_row34]
  change qp34 z (47 : Fin 48) = scale z * er10 (2*z/(1+z^2)) (23 : Fin 24)
  simp only [mul_neg, clear_re10 z hz0 hz1]
  norm_num [qp34, pre10, pim10, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (j : Fin (24+24)) :
    Q z 34 j = scale z * realification (2*z/(1+z^2)) 34 j := by
  fin_cases j
  · exact cleared_row34_c0 z hz0 hz1
  · exact cleared_row34_c1 z hz0 hz1
  · exact cleared_row34_c2 z hz0 hz1
  · exact cleared_row34_c3 z hz0 hz1
  · exact cleared_row34_c4 z hz0 hz1
  · exact cleared_row34_c5 z hz0 hz1
  · exact cleared_row34_c6 z hz0 hz1
  · exact cleared_row34_c7 z hz0 hz1
  · exact cleared_row34_c8 z hz0 hz1
  · exact cleared_row34_c9 z hz0 hz1
  · exact cleared_row34_c10 z hz0 hz1
  · exact cleared_row34_c11 z hz0 hz1
  · exact cleared_row34_c12 z hz0 hz1
  · exact cleared_row34_c13 z hz0 hz1
  · exact cleared_row34_c14 z hz0 hz1
  · exact cleared_row34_c15 z hz0 hz1
  · exact cleared_row34_c16 z hz0 hz1
  · exact cleared_row34_c17 z hz0 hz1
  · exact cleared_row34_c18 z hz0 hz1
  · exact cleared_row34_c19 z hz0 hz1
  · exact cleared_row34_c20 z hz0 hz1
  · exact cleared_row34_c21 z hz0 hz1
  · exact cleared_row34_c22 z hz0 hz1
  · exact cleared_row34_c23 z hz0 hz1
  · exact cleared_row34_c24 z hz0 hz1
  · exact cleared_row34_c25 z hz0 hz1
  · exact cleared_row34_c26 z hz0 hz1
  · exact cleared_row34_c27 z hz0 hz1
  · exact cleared_row34_c28 z hz0 hz1
  · exact cleared_row34_c29 z hz0 hz1
  · exact cleared_row34_c30 z hz0 hz1
  · exact cleared_row34_c31 z hz0 hz1
  · exact cleared_row34_c32 z hz0 hz1
  · exact cleared_row34_c33 z hz0 hz1
  · exact cleared_row34_c34 z hz0 hz1
  · exact cleared_row34_c35 z hz0 hz1
  · exact cleared_row34_c36 z hz0 hz1
  · exact cleared_row34_c37 z hz0 hz1
  · exact cleared_row34_c38 z hz0 hz1
  · exact cleared_row34_c39 z hz0 hz1
  · exact cleared_row34_c40 z hz0 hz1
  · exact cleared_row34_c41 z hz0 hz1
  · exact cleared_row34_c42 z hz0 hz1
  · exact cleared_row34_c43 z hz0 hz1
  · exact cleared_row34_c44 z hz0 hz1
  · exact cleared_row34_c45 z hz0 hz1
  · exact cleared_row34_c46 z hz0 hz1
  · exact cleared_row34_c47 z hz0 hz1

noncomputable def qp35 (z : ℝ) (j : Fin (24+24)) : ℝ := (if j = 10 then ((576) * z ^ 2 + (384) * z ^ 4 + (-2624) * z ^ 6 + (3328) * z ^ 8 + (-2624) * z ^ 10 + (384) * z ^ 12 + (576) * z ^ 14) else 0) + (if j = 20 then ((1152) * z ^ 2 + (5376) * z ^ 4 + (896) * z ^ 6 + (-14848) * z ^ 8 + (896) * z ^ 10 + (5376) * z ^ 12 + (1152) * z ^ 14) else 0) + (if j = 28 then ((-3072) * z ^ 3 + (3072) * z ^ 5 + (6144) * z ^ 7 + (-6144) * z ^ 9 + (-3072) * z ^ 11 + (3072) * z ^ 13) else 0) + (if j = 35 then ((81) * z ^ 0 + (3372) * z ^ 2 + (15652) * z ^ 4 + (980) * z ^ 6 + (-40170) * z ^ 8 + (980) * z ^ 10 + (15652) * z ^ 12 + (3372) * z ^ 14 + (81) * z ^ 16) else 0) + (if j = 36 then ((-72) * z ^ 0 + (-864) * z ^ 2 + (2016) * z ^ 4 + (864) * z ^ 6 + (-3888) * z ^ 8 + (864) * z ^ 10 + (2016) * z ^ 12 + (-864) * z ^ 14 + (-72) * z ^ 16) else 0) + (if j = 43 then ((72) * z ^ 0 + (-576) * z ^ 2 + (5856) * z ^ 4 + (1088) * z ^ 6 + (-12880) * z ^ 8 + (1088) * z ^ 10 + (5856) * z ^ 12 + (-576) * z ^ 14 + (72) * z ^ 16) else 0)

theorem q_embed35_c0 (z : ℝ)  : Q z 35 (0 : Fin 48) = B557.pev (if (0 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (0 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c1 (z : ℝ)  : Q z 35 (1 : Fin 48) = B557.pev (if (1 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (1 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c2 (z : ℝ)  : Q z 35 (2 : Fin 48) = B557.pev (if (2 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (2 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c3 (z : ℝ)  : Q z 35 (3 : Fin 48) = B557.pev (if (3 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (3 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c4 (z : ℝ)  : Q z 35 (4 : Fin 48) = B557.pev (if (4 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (4 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c5 (z : ℝ)  : Q z 35 (5 : Fin 48) = B557.pev (if (5 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (5 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c6 (z : ℝ)  : Q z 35 (6 : Fin 48) = B557.pev (if (6 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (6 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c7 (z : ℝ)  : Q z 35 (7 : Fin 48) = B557.pev (if (7 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (7 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c8 (z : ℝ)  : Q z 35 (8 : Fin 48) = B557.pev (if (8 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (8 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c9 (z : ℝ)  : Q z 35 (9 : Fin 48) = B557.pev (if (9 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (9 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c10 (z : ℝ)  : Q z 35 (10 : Fin 48) = B557.pev (if (10 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (10 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c11 (z : ℝ)  : Q z 35 (11 : Fin 48) = B557.pev (if (11 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (11 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c12 (z : ℝ)  : Q z 35 (12 : Fin 48) = B557.pev (if (12 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (12 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c13 (z : ℝ)  : Q z 35 (13 : Fin 48) = B557.pev (if (13 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (13 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c14 (z : ℝ)  : Q z 35 (14 : Fin 48) = B557.pev (if (14 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (14 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c15 (z : ℝ)  : Q z 35 (15 : Fin 48) = B557.pev (if (15 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (15 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c16 (z : ℝ)  : Q z 35 (16 : Fin 48) = B557.pev (if (16 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (16 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c17 (z : ℝ)  : Q z 35 (17 : Fin 48) = B557.pev (if (17 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (17 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c18 (z : ℝ)  : Q z 35 (18 : Fin 48) = B557.pev (if (18 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (18 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c19 (z : ℝ)  : Q z 35 (19 : Fin 48) = B557.pev (if (19 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (19 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c20 (z : ℝ)  : Q z 35 (20 : Fin 48) = B557.pev (if (20 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (20 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c21 (z : ℝ)  : Q z 35 (21 : Fin 48) = B557.pev (if (21 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (21 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c22 (z : ℝ)  : Q z 35 (22 : Fin 48) = B557.pev (if (22 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (22 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c23 (z : ℝ)  : Q z 35 (23 : Fin 48) = B557.pev (if (23 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (23 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c24 (z : ℝ)  : Q z 35 (24 : Fin 48) = B557.pev (if (24 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (24 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c25 (z : ℝ)  : Q z 35 (25 : Fin 48) = B557.pev (if (25 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (25 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c26 (z : ℝ)  : Q z 35 (26 : Fin 48) = B557.pev (if (26 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (26 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c27 (z : ℝ)  : Q z 35 (27 : Fin 48) = B557.pev (if (27 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (27 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c28 (z : ℝ)  : Q z 35 (28 : Fin 48) = B557.pev (if (28 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (28 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c29 (z : ℝ)  : Q z 35 (29 : Fin 48) = B557.pev (if (29 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (29 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c30 (z : ℝ)  : Q z 35 (30 : Fin 48) = B557.pev (if (30 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (30 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c31 (z : ℝ)  : Q z 35 (31 : Fin 48) = B557.pev (if (31 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (31 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c32 (z : ℝ)  : Q z 35 (32 : Fin 48) = B557.pev (if (32 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (32 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c33 (z : ℝ)  : Q z 35 (33 : Fin 48) = B557.pev (if (33 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (33 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c34 (z : ℝ)  : Q z 35 (34 : Fin 48) = B557.pev (if (34 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (34 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c35 (z : ℝ)  : Q z 35 (35 : Fin 48) = B557.pev (if (35 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (35 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c36 (z : ℝ)  : Q z 35 (36 : Fin 48) = B557.pev (if (36 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (36 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c37 (z : ℝ)  : Q z 35 (37 : Fin 48) = B557.pev (if (37 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (37 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c38 (z : ℝ)  : Q z 35 (38 : Fin 48) = B557.pev (if (38 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (38 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c39 (z : ℝ)  : Q z 35 (39 : Fin 48) = B557.pev (if (39 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (39 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c40 (z : ℝ)  : Q z 35 (40 : Fin 48) = B557.pev (if (40 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (40 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c41 (z : ℝ)  : Q z 35 (41 : Fin 48) = B557.pev (if (41 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (41 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c42 (z : ℝ)  : Q z 35 (42 : Fin 48) = B557.pev (if (42 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (42 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c43 (z : ℝ)  : Q z 35 (43 : Fin 48) = B557.pev (if (43 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (43 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c44 (z : ℝ)  : Q z 35 (44 : Fin 48) = B557.pev (if (44 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (44 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c45 (z : ℝ)  : Q z 35 (45 : Fin 48) = B557.pev (if (45 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (45 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c46 (z : ℝ)  : Q z 35 (46 : Fin 48) = B557.pev (if (46 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (46 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35_c47 (z : ℝ)  : Q z 35 (47 : Fin 48) = B557.pev (if (47 : Fin 48).val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf (47 : Fin 48).val) else []) z  := by
  norm_num [Q, idx, tab, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.coe_ofNat_eq_mod]

theorem q_embed35 (z : ℝ) (j : Fin (24+24)) : Q z 35 j = B557.pev (if j.val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf j.val) else []) z  := by
  fin_cases j
  · exact q_embed35_c0 z
  · exact q_embed35_c1 z
  · exact q_embed35_c2 z
  · exact q_embed35_c3 z
  · exact q_embed35_c4 z
  · exact q_embed35_c5 z
  · exact q_embed35_c6 z
  · exact q_embed35_c7 z
  · exact q_embed35_c8 z
  · exact q_embed35_c9 z
  · exact q_embed35_c10 z
  · exact q_embed35_c11 z
  · exact q_embed35_c12 z
  · exact q_embed35_c13 z
  · exact q_embed35_c14 z
  · exact q_embed35_c15 z
  · exact q_embed35_c16 z
  · exact q_embed35_c17 z
  · exact q_embed35_c18 z
  · exact q_embed35_c19 z
  · exact q_embed35_c20 z
  · exact q_embed35_c21 z
  · exact q_embed35_c22 z
  · exact q_embed35_c23 z
  · exact q_embed35_c24 z
  · exact q_embed35_c25 z
  · exact q_embed35_c26 z
  · exact q_embed35_c27 z
  · exact q_embed35_c28 z
  · exact q_embed35_c29 z
  · exact q_embed35_c30 z
  · exact q_embed35_c31 z
  · exact q_embed35_c32 z
  · exact q_embed35_c33 z
  · exact q_embed35_c34 z
  · exact q_embed35_c35 z
  · exact q_embed35_c36 z
  · exact q_embed35_c37 z
  · exact q_embed35_c38 z
  · exact q_embed35_c39 z
  · exact q_embed35_c40 z
  · exact q_embed35_c41 z
  · exact q_embed35_c42 z
  · exact q_embed35_c43 z
  · exact q_embed35_c44 z
  · exact q_embed35_c45 z
  · exact q_embed35_c46 z
  · exact q_embed35_c47 z

theorem q_lists35 : ∀ j : Fin (24+24), (if j.val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then B557.pget B074.Q_n3g1 7 (([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ).idxOf j.val) else []) = if j = 10 then [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] else if j = 20 then [0, 0, 1152, 0, 5376, 0, 896, 0, -14848, 0, 896, 0, 5376, 0, 1152, 0, 0] else if j = 28 then [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] else if j = 35 then [81, 0, 3372, 0, 15652, 0, 980, 0, -40170, 0, 980, 0, 15652, 0, 3372, 0, 81] else if j = 36 then [-72, 0, -864, 0, 2016, 0, 864, 0, -3888, 0, 864, 0, 2016, 0, -864, 0, -72] else if j = 43 then [72, 0, -576, 0, 5856, 0, 1088, 0, -12880, 0, 1088, 0, 5856, 0, -576, 0, 72] else if j.val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else [] := by
  decide +kernel

theorem q_row35_c0 (z : ℝ)  : Q z 35 (0 : Fin 48) = qp35 z (0 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c1 (z : ℝ)  : Q z 35 (1 : Fin 48) = qp35 z (1 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c2 (z : ℝ)  : Q z 35 (2 : Fin 48) = qp35 z (2 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c3 (z : ℝ)  : Q z 35 (3 : Fin 48) = qp35 z (3 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c4 (z : ℝ)  : Q z 35 (4 : Fin 48) = qp35 z (4 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c5 (z : ℝ)  : Q z 35 (5 : Fin 48) = qp35 z (5 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c6 (z : ℝ)  : Q z 35 (6 : Fin 48) = qp35 z (6 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c7 (z : ℝ)  : Q z 35 (7 : Fin 48) = qp35 z (7 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c8 (z : ℝ)  : Q z 35 (8 : Fin 48) = qp35 z (8 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c9 (z : ℝ)  : Q z 35 (9 : Fin 48) = qp35 z (9 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c10 (z : ℝ)  : Q z 35 (10 : Fin 48) = qp35 z (10 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c11 (z : ℝ)  : Q z 35 (11 : Fin 48) = qp35 z (11 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c12 (z : ℝ)  : Q z 35 (12 : Fin 48) = qp35 z (12 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c13 (z : ℝ)  : Q z 35 (13 : Fin 48) = qp35 z (13 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c14 (z : ℝ)  : Q z 35 (14 : Fin 48) = qp35 z (14 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c15 (z : ℝ)  : Q z 35 (15 : Fin 48) = qp35 z (15 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c16 (z : ℝ)  : Q z 35 (16 : Fin 48) = qp35 z (16 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c17 (z : ℝ)  : Q z 35 (17 : Fin 48) = qp35 z (17 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c18 (z : ℝ)  : Q z 35 (18 : Fin 48) = qp35 z (18 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c19 (z : ℝ)  : Q z 35 (19 : Fin 48) = qp35 z (19 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c20 (z : ℝ)  : Q z 35 (20 : Fin 48) = qp35 z (20 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c21 (z : ℝ)  : Q z 35 (21 : Fin 48) = qp35 z (21 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c22 (z : ℝ)  : Q z 35 (22 : Fin 48) = qp35 z (22 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c23 (z : ℝ)  : Q z 35 (23 : Fin 48) = qp35 z (23 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c24 (z : ℝ)  : Q z 35 (24 : Fin 48) = qp35 z (24 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c25 (z : ℝ)  : Q z 35 (25 : Fin 48) = qp35 z (25 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c26 (z : ℝ)  : Q z 35 (26 : Fin 48) = qp35 z (26 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c27 (z : ℝ)  : Q z 35 (27 : Fin 48) = qp35 z (27 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c28 (z : ℝ)  : Q z 35 (28 : Fin 48) = qp35 z (28 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c29 (z : ℝ)  : Q z 35 (29 : Fin 48) = qp35 z (29 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c30 (z : ℝ)  : Q z 35 (30 : Fin 48) = qp35 z (30 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c31 (z : ℝ)  : Q z 35 (31 : Fin 48) = qp35 z (31 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c32 (z : ℝ)  : Q z 35 (32 : Fin 48) = qp35 z (32 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c33 (z : ℝ)  : Q z 35 (33 : Fin 48) = qp35 z (33 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c34 (z : ℝ)  : Q z 35 (34 : Fin 48) = qp35 z (34 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c35 (z : ℝ)  : Q z 35 (35 : Fin 48) = qp35 z (35 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c36 (z : ℝ)  : Q z 35 (36 : Fin 48) = qp35 z (36 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c37 (z : ℝ)  : Q z 35 (37 : Fin 48) = qp35 z (37 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c38 (z : ℝ)  : Q z 35 (38 : Fin 48) = qp35 z (38 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c39 (z : ℝ)  : Q z 35 (39 : Fin 48) = qp35 z (39 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c40 (z : ℝ)  : Q z 35 (40 : Fin 48) = qp35 z (40 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c41 (z : ℝ)  : Q z 35 (41 : Fin 48) = qp35 z (41 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c42 (z : ℝ)  : Q z 35 (42 : Fin 48) = qp35 z (42 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c43 (z : ℝ)  : Q z 35 (43 : Fin 48) = qp35 z (43 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c44 (z : ℝ)  : Q z 35 (44 : Fin 48) = qp35 z (44 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c45 (z : ℝ)  : Q z 35 (45 : Fin 48) = qp35 z (45 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c46 (z : ℝ)  : Q z 35 (46 : Fin 48) = qp35 z (46 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35_c47 (z : ℝ)  : Q z 35 (47 : Fin 48) = qp35 z (47 : Fin 48)  := by
  rw [q_embed35, q_lists35]
  norm_num [qp35, B557.pev, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem q_row35 (z : ℝ) (j : Fin (24+24)) : Q z 35 j = qp35 z j  := by
  fin_cases j
  · exact q_row35_c0 z
  · exact q_row35_c1 z
  · exact q_row35_c2 z
  · exact q_row35_c3 z
  · exact q_row35_c4 z
  · exact q_row35_c5 z
  · exact q_row35_c6 z
  · exact q_row35_c7 z
  · exact q_row35_c8 z
  · exact q_row35_c9 z
  · exact q_row35_c10 z
  · exact q_row35_c11 z
  · exact q_row35_c12 z
  · exact q_row35_c13 z
  · exact q_row35_c14 z
  · exact q_row35_c15 z
  · exact q_row35_c16 z
  · exact q_row35_c17 z
  · exact q_row35_c18 z
  · exact q_row35_c19 z
  · exact q_row35_c20 z
  · exact q_row35_c21 z
  · exact q_row35_c22 z
  · exact q_row35_c23 z
  · exact q_row35_c24 z
  · exact q_row35_c25 z
  · exact q_row35_c26 z
  · exact q_row35_c27 z
  · exact q_row35_c28 z
  · exact q_row35_c29 z
  · exact q_row35_c30 z
  · exact q_row35_c31 z
  · exact q_row35_c32 z
  · exact q_row35_c33 z
  · exact q_row35_c34 z
  · exact q_row35_c35 z
  · exact q_row35_c36 z
  · exact q_row35_c37 z
  · exact q_row35_c38 z
  · exact q_row35_c39 z
  · exact q_row35_c40 z
  · exact q_row35_c41 z
  · exact q_row35_c42 z
  · exact q_row35_c43 z
  · exact q_row35_c44 z
  · exact q_row35_c45 z
  · exact q_row35_c46 z
  · exact q_row35_c47 z



theorem realification_row35_c0 (h : ℝ)  : realification h 35 (0 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (0 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c1 (h : ℝ)  : realification h 35 (1 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (1 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c2 (h : ℝ)  : realification h 35 (2 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (2 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c3 (h : ℝ)  : realification h 35 (3 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (3 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c4 (h : ℝ)  : realification h 35 (4 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (4 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c5 (h : ℝ)  : realification h 35 (5 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (5 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c6 (h : ℝ)  : realification h 35 (6 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (6 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c7 (h : ℝ)  : realification h 35 (7 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (7 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c8 (h : ℝ)  : realification h 35 (8 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (8 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c9 (h : ℝ)  : realification h 35 (9 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (9 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c10 (h : ℝ)  : realification h 35 (10 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (10 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c11 (h : ℝ)  : realification h 35 (11 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (11 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c12 (h : ℝ)  : realification h 35 (12 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (12 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c13 (h : ℝ)  : realification h 35 (13 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (13 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c14 (h : ℝ)  : realification h 35 (14 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (14 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c15 (h : ℝ)  : realification h 35 (15 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (15 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c16 (h : ℝ)  : realification h 35 (16 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (16 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c17 (h : ℝ)  : realification h 35 (17 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (17 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c18 (h : ℝ)  : realification h 35 (18 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (18 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c19 (h : ℝ)  : realification h 35 (19 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (19 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c20 (h : ℝ)  : realification h 35 (20 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (20 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c21 (h : ℝ)  : realification h 35 (21 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (21 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c22 (h : ℝ)  : realification h 35 (22 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (22 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c23 (h : ℝ)  : realification h 35 (23 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (23 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c24 (h : ℝ)  : realification h 35 (24 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (24 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c25 (h : ℝ)  : realification h 35 (25 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (25 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c26 (h : ℝ)  : realification h 35 (26 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (26 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c27 (h : ℝ)  : realification h 35 (27 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (27 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c28 (h : ℝ)  : realification h 35 (28 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (28 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c29 (h : ℝ)  : realification h 35 (29 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (29 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c30 (h : ℝ)  : realification h 35 (30 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (30 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c31 (h : ℝ)  : realification h 35 (31 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (31 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c32 (h : ℝ)  : realification h 35 (32 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (32 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c33 (h : ℝ)  : realification h 35 (33 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (33 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c34 (h : ℝ)  : realification h 35 (34 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (34 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c35 (h : ℝ)  : realification h 35 (35 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (35 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c36 (h : ℝ)  : realification h 35 (36 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (36 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c37 (h : ℝ)  : realification h 35 (37 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (37 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c38 (h : ℝ)  : realification h 35 (38 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (38 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c39 (h : ℝ)  : realification h 35 (39 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (39 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c40 (h : ℝ)  : realification h 35 (40 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (40 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c41 (h : ℝ)  : realification h 35 (41 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (41 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c42 (h : ℝ)  : realification h 35 (42 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (42 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c43 (h : ℝ)  : realification h 35 (43 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (43 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c44 (h : ℝ)  : realification h 35 (44 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (44 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c45 (h : ℝ)  : realification h 35 (45 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (45 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c46 (h : ℝ)  : realification h 35 (46 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (46 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35_c47 (h : ℝ)  : realification h 35 (47 : Fin 48) =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) (47 : Fin 48)  := by
  norm_num [realification, Fin.addCases, castLT11, subNat35, residual_row11, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row35 (h : ℝ) (j : Fin (24+24)) : realification h 35 j =
    Fin.addCases (fun c => ei11 h c) (fun c => er11 h c) j  := by
  fin_cases j
  · exact realification_row35_c0 h
  · exact realification_row35_c1 h
  · exact realification_row35_c2 h
  · exact realification_row35_c3 h
  · exact realification_row35_c4 h
  · exact realification_row35_c5 h
  · exact realification_row35_c6 h
  · exact realification_row35_c7 h
  · exact realification_row35_c8 h
  · exact realification_row35_c9 h
  · exact realification_row35_c10 h
  · exact realification_row35_c11 h
  · exact realification_row35_c12 h
  · exact realification_row35_c13 h
  · exact realification_row35_c14 h
  · exact realification_row35_c15 h
  · exact realification_row35_c16 h
  · exact realification_row35_c17 h
  · exact realification_row35_c18 h
  · exact realification_row35_c19 h
  · exact realification_row35_c20 h
  · exact realification_row35_c21 h
  · exact realification_row35_c22 h
  · exact realification_row35_c23 h
  · exact realification_row35_c24 h
  · exact realification_row35_c25 h
  · exact realification_row35_c26 h
  · exact realification_row35_c27 h
  · exact realification_row35_c28 h
  · exact realification_row35_c29 h
  · exact realification_row35_c30 h
  · exact realification_row35_c31 h
  · exact realification_row35_c32 h
  · exact realification_row35_c33 h
  · exact realification_row35_c34 h
  · exact realification_row35_c35 h
  · exact realification_row35_c36 h
  · exact realification_row35_c37 h
  · exact realification_row35_c38 h
  · exact realification_row35_c39 h
  · exact realification_row35_c40 h
  · exact realification_row35_c41 h
  · exact realification_row35_c42 h
  · exact realification_row35_c43 h
  · exact realification_row35_c44 h
  · exact realification_row35_c45 h
  · exact realification_row35_c46 h
  · exact realification_row35_c47 h

theorem cleared_row35_c0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (0 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (0 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (0 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (0 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (1 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (1 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (1 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (1 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (2 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (2 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (2 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (2 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (3 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (3 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (3 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (3 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (4 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (4 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (4 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (4 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (5 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (5 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (5 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (5 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (6 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (6 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (6 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (6 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (7 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (7 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (7 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (7 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (8 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (8 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (8 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (8 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (9 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (9 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (9 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (9 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (10 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (10 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (10 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (10 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (11 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (11 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (11 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (11 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (12 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (12 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (12 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (12 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (13 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (13 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (13 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (13 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (14 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (14 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (14 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (14 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (15 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (15 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (15 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (15 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (16 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (16 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (16 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (16 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (17 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (17 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (17 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (17 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (18 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (18 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (18 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (18 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (19 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (19 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (19 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (19 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (20 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (20 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (20 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (20 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (21 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (21 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (21 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (21 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (22 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (22 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (22 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (22 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (23 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (23 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (23 : Fin 48) = scale z * ei11 (2*z/(1+z^2)) (23 : Fin 24)
  simp only [mul_neg, clear_im11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (24 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (24 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (24 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (0 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (25 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (25 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (25 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (1 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (26 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (26 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (26 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (2 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (27 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (27 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (27 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (3 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (28 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (28 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (28 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (4 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (29 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (29 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (29 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (5 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (30 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (30 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (30 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (6 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (31 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (31 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (31 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (7 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (32 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (32 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (32 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (8 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (33 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (33 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (33 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (9 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (34 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (34 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (34 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (10 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (35 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (35 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (35 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (11 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (36 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (36 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (36 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (12 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (37 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (37 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (37 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (13 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (38 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (38 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (38 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (14 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (39 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (39 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (39 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (15 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (40 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (40 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (40 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (16 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (41 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (41 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (41 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (17 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (42 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (42 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (42 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (18 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (43 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (43 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (43 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (19 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (44 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (44 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (44 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (20 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (45 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (45 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (45 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (21 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (46 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (46 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (46 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (22 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35_c47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Q z 35 (47 : Fin 48) = scale z * realification (2*z/(1+z^2)) 35 (47 : Fin 48) := by
  rw [q_row35, realification_row35]
  change qp35 z (47 : Fin 48) = scale z * er11 (2*z/(1+z^2)) (23 : Fin 24)
  simp only [mul_neg, clear_re11 z hz0 hz1]
  norm_num [qp35, pre11, pim11, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem cleared_row35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (j : Fin (24+24)) :
    Q z 35 j = scale z * realification (2*z/(1+z^2)) 35 j := by
  fin_cases j
  · exact cleared_row35_c0 z hz0 hz1
  · exact cleared_row35_c1 z hz0 hz1
  · exact cleared_row35_c2 z hz0 hz1
  · exact cleared_row35_c3 z hz0 hz1
  · exact cleared_row35_c4 z hz0 hz1
  · exact cleared_row35_c5 z hz0 hz1
  · exact cleared_row35_c6 z hz0 hz1
  · exact cleared_row35_c7 z hz0 hz1
  · exact cleared_row35_c8 z hz0 hz1
  · exact cleared_row35_c9 z hz0 hz1
  · exact cleared_row35_c10 z hz0 hz1
  · exact cleared_row35_c11 z hz0 hz1
  · exact cleared_row35_c12 z hz0 hz1
  · exact cleared_row35_c13 z hz0 hz1
  · exact cleared_row35_c14 z hz0 hz1
  · exact cleared_row35_c15 z hz0 hz1
  · exact cleared_row35_c16 z hz0 hz1
  · exact cleared_row35_c17 z hz0 hz1
  · exact cleared_row35_c18 z hz0 hz1
  · exact cleared_row35_c19 z hz0 hz1
  · exact cleared_row35_c20 z hz0 hz1
  · exact cleared_row35_c21 z hz0 hz1
  · exact cleared_row35_c22 z hz0 hz1
  · exact cleared_row35_c23 z hz0 hz1
  · exact cleared_row35_c24 z hz0 hz1
  · exact cleared_row35_c25 z hz0 hz1
  · exact cleared_row35_c26 z hz0 hz1
  · exact cleared_row35_c27 z hz0 hz1
  · exact cleared_row35_c28 z hz0 hz1
  · exact cleared_row35_c29 z hz0 hz1
  · exact cleared_row35_c30 z hz0 hz1
  · exact cleared_row35_c31 z hz0 hz1
  · exact cleared_row35_c32 z hz0 hz1
  · exact cleared_row35_c33 z hz0 hz1
  · exact cleared_row35_c34 z hz0 hz1
  · exact cleared_row35_c35 z hz0 hz1
  · exact cleared_row35_c36 z hz0 hz1
  · exact cleared_row35_c37 z hz0 hz1
  · exact cleared_row35_c38 z hz0 hz1
  · exact cleared_row35_c39 z hz0 hz1
  · exact cleared_row35_c40 z hz0 hz1
  · exact cleared_row35_c41 z hz0 hz1
  · exact cleared_row35_c42 z hz0 hz1
  · exact cleared_row35_c43 z hz0 hz1
  · exact cleared_row35_c44 z hz0 hz1
  · exact cleared_row35_c45 z hz0 hz1
  · exact cleared_row35_c46 z hz0 hz1
  · exact cleared_row35_c47 z hz0 hz1

theorem literal_low074_mode_3_row_10
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 10 ∨ i.val = 34) :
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
    Q i j = (16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Er i j  := by
  intro idx tab Q h Fn Mn E Er
  change CPhysLow074Mode3Rows10_11Clearing240.Q z i j = scale z * realification h i j
  rcases hi with hi | hi
  · have he : i = (10 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    exact cleared_row10 z hz0 hz1 j
  · have he : i = (34 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    exact cleared_row34 z hz0 hz1 j

theorem literal_low074_mode_3_row_11
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 11 ∨ i.val = 35) :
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
    Q i j = (16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Er i j  := by
  intro idx tab Q h Fn Mn E Er
  change CPhysLow074Mode3Rows10_11Clearing240.Q z i j = scale z * realification h i j
  rcases hi with hi | hi
  · have he : i = (11 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    exact cleared_row11 z hz0 hz1 j
  · have he : i = (35 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    exact cleared_row35 z hz0 hz1 j

end CPhysLow074Mode3Rows10_11Clearing240
