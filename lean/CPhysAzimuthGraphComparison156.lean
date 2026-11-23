import CPhysFrameSquareBound106

set_option autoImplicit false
namespace CPhysAzimuthGraphComparison156
open KWCPhys363

theorem square_nonneg (u : C24) : 0 ≤ square u := by
  exact Finset.sum_nonneg fun k _ => sq_nonneg ‖u k‖

theorem square_sub_le (x y : C24) :
    square (x - y) ≤ 2 * square x + 2 * square y := by
  have hk : ∀ k : Fin 24, ‖x k - y k‖ ^ 2 ≤ 2 * ‖x k‖ ^ 2 + 2 * ‖y k‖ ^ 2 := by
    intro k
    have ht := norm_sub_le (x k) (y k)
    have hn := norm_nonneg (x k - y k)
    have hx := norm_nonneg (x k)
    have hy := norm_nonneg (y k)
    nlinarith [sq_nonneg (‖x k‖ - ‖y k‖)]
  calc
    _ ≤ ∑ k : Fin 24, (2 * ‖x k‖ ^ 2 + 2 * ‖y k‖ ^ 2) :=
      Finset.sum_le_sum fun k _ => hk k
    _ = _ := by simp only [square, Finset.sum_add_distrib, Finset.mul_sum]

theorem square_real_smul (r : ℝ) (u : C24) :
    square ((r : ℂ) • u) = r ^ 2 * square u := by
  simp [square, norm_smul, mul_pow, Finset.mul_sum]

theorem p_pos (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : 0 < p h := by
  unfold p
  nlinarith

theorem a_square_le (h : ℝ) : (a h) ^ 2 ≤ 4 * (p h) ^ 2 := by
  have hq : 1 ≤ q h := by unfold q; nlinarith [sq_nonneg h]
  have hq0 : 0 < q h := lt_of_lt_of_le (by norm_num) hq
  have hq2 : 1 ≤ (q h) ^ 2 := by nlinarith
  rw [a, div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hq0)).2
  nlinarith [mul_nonneg (sq_nonneg (p h)) (sub_nonneg.mpr hq2)]

theorem vector_comparison (h : ℝ) (hp : 0 < p h) (v u : C24) :
    square v / p h ≤
      2 * square (v + (a h : ℂ) • mv L u) / p h + 8 * p h * square u := by
  have ht := square_sub_le (v + (a h : ℂ) • mv L u) ((a h : ℂ) • mv L u)
  rw [add_sub_cancel_right, square_real_smul] at ht
  have hl := CPhysFrameSquareBound106.square_L_le u
  have hs := mul_le_mul_of_nonneg_left hl (sq_nonneg (a h))
  have ha := mul_le_mul_of_nonneg_right (a_square_le h) (square_nonneg u)
  have hb : square v ≤ 2 * square (v + (a h : ℂ) • mv L u) +
      8 * (p h) ^ 2 * square u := by nlinarith
  calc
    _ ≤ (2 * square (v + (a h : ℂ) • mv L u) + 8 * (p h) ^ 2 * square u) / p h :=
      div_le_div_of_nonneg_right hb hp.le
    _ = _ := by field_simp; ring

theorem ordinary_azimuth_le_covariant
    (n : ℤ) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (u : C24) :
    let v : C24 := fun k => Complex.I * (n : ℂ) * u k + mv G u k
    square v / p h ≤
      2 * square (v + (a h : ℂ) • mv L u) / p h +
        8 * p h * square u := by
  exact vector_comparison h (p_pos h hh0 hh1) _ u

end CPhysAzimuthGraphComparison156
