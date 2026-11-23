import Input1DiskSquareTransfer1579
set_option autoImplicit false
open KWKerRealSourceBindCore717
namespace Input1Case4Recover064

theorem pairing_factor (v : V) (q : Space) :
    (∑ j : Fin 3, (((modelHiggs q 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs q 1 j : ℝ) : ℂ)) *
      (((v ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((v ((5 : Fin 8), j) : ℝ) : ℂ)) / 2) =
    -((((q 0 ^ 2 - q 1 ^ 2) / (2 * q 2 * modelQ q) : ℝ) : ℂ) +
        Complex.I * (((2 * q 0 * q 1) / (2 * q 2 * modelQ q) : ℝ) : ℂ)) *
      ((((v ((4 : Fin 8), 0) : ℝ) : ℂ) - Complex.I * ((v ((5 : Fin 8), 0) : ℝ) : ℂ)) / 2 -
        Complex.I * ((((v ((4 : Fin 8), 1) : ℝ) : ℂ) - Complex.I * ((v ((5 : Fin 8), 1) : ℝ) : ℂ)) / 2)) := by
  simp only [Fin.sum_univ_three, modelHiggs, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sigma, EuclideanSpace.single_apply]
  apply Complex.ext <;> simp <;> ring

theorem w_eq_of_pairing_zero (v : V) (q : Space) (hq : 0 < q 2) (hz : q 0 ^ 2 + q 1 ^ 2 ≠ 0)
    (hh : (∑ j : Fin 3, (((modelHiggs q 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs q 1 j : ℝ) : ℂ)) *
      (((v ((4 : Fin 8), j) : ℝ) : ℂ) - Complex.I * ((v ((5 : Fin 8), j) : ℝ) : ℂ)) / 2) = 0) :
    v ((4 : Fin 8), 0) = v ((5 : Fin 8), 1) ∧ v ((4 : Fin 8), 1) = -v ((5 : Fin 8), 0) := by
  rw [pairing_factor] at hh
  have hQ : 0 < modelQ q := by
    unfold modelQ
    have : 0 < q 2 ^ 2 := sq_pos_of_pos hq
    positivity
  have hd : 2 * q 2 * modelQ q ≠ 0 := ne_of_gt (by positivity)
  have hc : -((((q 0 ^ 2 - q 1 ^ 2) / (2 * q 2 * modelQ q) : ℝ) : ℂ) +
      Complex.I * (((2 * q 0 * q 1) / (2 * q 2 * modelQ q) : ℝ) : ℂ)) ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im,
      zero_mul, one_mul, sub_zero, zero_sub, add_zero, zero_add, neg_eq_zero] at hr hi
    have ha : q 0 ^ 2 - q 1 ^ 2 = 0 := (div_eq_zero_iff.mp hr).resolve_right hd
    have hb : 2 * q 0 * q 1 = 0 := (div_eq_zero_iff.mp hi).resolve_right hd
    apply hz
    rcases mul_eq_zero.mp hb with h | h
    · rcases mul_eq_zero.mp h with h | h
      · norm_num at h
      · nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    · nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have he := (mul_eq_zero.mp hh).resolve_left hc
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp at hr hi
  constructor <;> linarith

end Input1Case4Recover064
