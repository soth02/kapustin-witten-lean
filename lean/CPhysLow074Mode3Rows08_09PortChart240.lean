import CPhysLow074Mode3Rows08_09PortAlgebra240
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows08_09Clearing240
noncomputable def hh (z : ℝ) : ℝ := 2*z/(1+z^2)
noncomputable def scale (z : ℝ) : ℝ := 16*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2
theorem d_ne (z : ℝ) : 1+z^2 ≠ 0 := by positivity
theorem k_ne (z : ℝ) : 3+10*z^2+3*z^4 ≠ 0 := by positivity
theorem b_pos (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : 0 < 1-z^2 := by nlinarith
theorem chart_p (z : ℝ) : p (hh z) = ((1-z^2)/(1+z^2))^2 := by
  unfold p hh
  field_simp [d_ne z]
  <;> ring
theorem chart_s (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : s (hh z) = (1-z^2)/(1+z^2) := by
  unfold s
  rw [chart_p, Real.sqrt_sq_eq_abs, abs_of_pos (div_pos (b_pos z hz0 hz1) (by positivity))]
theorem chart_q (z : ℝ) : q (hh z) = (3+10*z^2+3*z^4)/(3*(1+z^2)^2) := by
  unfold q hh
  field_simp [d_ne z]
  <;> ring
theorem chart_a (z : ℝ) : a (hh z) = -6*(1-z^2)^2/(3+10*z^2+3*z^4) := by
  unfold a
  rw [chart_p, chart_q]
  field_simp [d_ne z, k_ne z]
  <;> ring

theorem weight_I (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (9 / p (hh z) + 1 / (4*(hh z)^2) + 6 - 9*(hh z)^2/p (hh z)) = (1-z^2)^2*(3+10*z^2+3*z^4)^2*((1+z^2)^2+240*z^2) := by
  have hz : z ≠ 0 := ne_of_gt hz0
  have hb : 1-z^2 ≠ 0 := ne_of_gt (b_pos z hz0 hz1)
  simp only [chart_p, chart_q, chart_a, chart_s z hz0 hz1]
  simp only [scale, hh]
  field_simp [d_ne z, k_ne z, hz, hb]
  <;> ring
theorem weight_GG (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (-1/p (hh z)+(hh z)^2/p (hh z)) = -16*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2 := by
  have hz : z ≠ 0 := ne_of_gt hz0
  have hb : 1-z^2 ≠ 0 := ne_of_gt (b_pos z hz0 hz1)
  simp only [chart_p, chart_q, chart_a, chart_s z hz0 hz1]
  simp only [scale, hh]
  field_simp [d_ne z, k_ne z, hz, hb]
  <;> ring
theorem weight_GL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (-2*a (hh z)/p (hh z)) = 192*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)*(1+z^2)^2 := by
  have hz : z ≠ 0 := ne_of_gt hz0
  have hb : 1-z^2 ≠ 0 := ne_of_gt (b_pos z hz0 hz1)
  simp only [chart_p, chart_q, chart_a, chart_s z hz0 hz1]
  simp only [scale, hh]
  field_simp [d_ne z, k_ne z, hz, hb]
  <;> ring
theorem weight_LL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (-(a (hh z))^2/p (hh z)) = -576*z^2*(1-z^2)^4*(1+z^2)^2 := by
  have hz : z ≠ 0 := ne_of_gt hz0
  have hb : 1-z^2 ≠ 0 := ne_of_gt (b_pos z hz0 hz1)
  simp only [chart_p, chart_q, chart_a, chart_s z hz0 hz1]
  simp only [scale, hh]
  field_simp [d_ne z, k_ne z, hz, hb]
  <;> ring
theorem weight_C4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (((hh z)^2*(q (hh z))^2)⁻¹*(s (hh z))^4) = 36*(1-z^2)^6*(1+z^2)^2 := by
  have hz : z ≠ 0 := ne_of_gt hz0
  have hb : 1-z^2 ≠ 0 := ne_of_gt (b_pos z hz0 hz1)
  simp only [chart_p, chart_q, chart_a, chart_s z hz0 hz1]
  simp only [scale, hh]
  field_simp [d_ne z, k_ne z, hz, hb]
  <;> ring
theorem weight_C2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (((hh z)^2*(q (hh z))^2)⁻¹*((s (hh z))^2*(hh z)^2)) = 144*z^2*(1-z^2)^4*(1+z^2)^2 := by
  have hz : z ≠ 0 := ne_of_gt hz0
  have hb : 1-z^2 ≠ 0 := ne_of_gt (b_pos z hz0 hz1)
  simp only [chart_p, chart_q, chart_a, chart_s z hz0 hz1]
  simp only [scale, hh]
  field_simp [d_ne z, k_ne z, hz, hb]
  <;> ring
theorem weight_C1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (((hh z)^2*(q (hh z))^2)⁻¹*(s (hh z)*(hh z)^3)) = 288*z^3*(1-z^2)^3*(1+z^2)^2 := by
  have hz : z ≠ 0 := ne_of_gt hz0
  have hb : 1-z^2 ≠ 0 := ne_of_gt (b_pos z hz0 hz1)
  simp only [chart_p, chart_q, chart_a, chart_s z hz0 hz1]
  simp only [scale, hh]
  field_simp [d_ne z, k_ne z, hz, hb]
  <;> ring
theorem weight_C0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (((hh z)^2*(q (hh z))^2)⁻¹*(hh z)^4) = 576*z^4*(1-z^2)^2*(1+z^2)^2 := by
  have hz : z ≠ 0 := ne_of_gt hz0
  have hb : 1-z^2 ≠ 0 := ne_of_gt (b_pos z hz0 hz1)
  simp only [chart_p, chart_q, chart_a, chart_s z hz0 hz1]
  simp only [scale, hh]
  field_simp [d_ne z, k_ne z, hz, hb]
  <;> ring
theorem weight_G (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (-6/p (hh z)-2+6*(hh z)^2/p (hh z)) = -128*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2 := by
  have hz : z ≠ 0 := ne_of_gt hz0
  have hb : 1-z^2 ≠ 0 := ne_of_gt (b_pos z hz0 hz1)
  simp only [chart_p, chart_q, chart_a, chart_s z hz0 hz1]
  simp only [scale, hh]
  field_simp [d_ne z, k_ne z, hz, hb]
  <;> ring
theorem weight_L (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (-6*a (hh z)/p (hh z)) = 576*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)*(1+z^2)^2 := by
  have hz : z ≠ 0 := ne_of_gt hz0
  have hb : 1-z^2 ≠ 0 := ne_of_gt (b_pos z hz0 hz1)
  simp only [chart_p, chart_q, chart_a, chart_s z hz0 hz1]
  simp only [scale, hh]
  field_simp [d_ne z, k_ne z, hz, hb]
  <;> ring
theorem cleared_re (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin 24) :
    scale z * (E (hh z) i j).re =
    ((1-z^2)^2*(3+10*z^2+3*z^4)^2*((1+z^2)^2+240*z^2))*(1 : Mat24) i j +
    (-16*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2)*(G*G) i j +
    (192*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)*(1+z^2)^2)*(G*L) i j +
    (-576*z^2*(1-z^2)^4*(1+z^2)^2)*(L*L) i j +
    (36*(1-z^2)^6*(1+z^2)^2)*C4 i j +
    (144*z^2*(1-z^2)^4*(1+z^2)^2)*C2 i j +
    (288*z^3*(1-z^2)^3*(1+z^2)^2)*C1 i j +
    (576*z^4*(1-z^2)^2*(1+z^2)^2)*C0 i j := by
  rw [E_re]
  rw [normal_form]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  calc _ = (scale z * (9 / p (hh z) + 1 / (4*(hh z)^2) + 6 - 9*(hh z)^2/p (hh z)))*(1 : Mat24) i j +
    (scale z * (-1/p (hh z)+(hh z)^2/p (hh z)))*(G*G) i j +
    (scale z * (-2*a (hh z)/p (hh z)))*(G*L) i j +
    (scale z * (-(a (hh z))^2/p (hh z)))*(L*L) i j +
    (scale z * (((hh z)^2*(q (hh z))^2)⁻¹*(s (hh z))^4))*C4 i j +
    (scale z * (((hh z)^2*(q (hh z))^2)⁻¹*((s (hh z))^2*(hh z)^2)))*C2 i j +
    (scale z * (((hh z)^2*(q (hh z))^2)⁻¹*(s (hh z)*(hh z)^3)))*C1 i j +
    (scale z * (((hh z)^2*(q (hh z))^2)⁻¹*(hh z)^4))*C0 i j := by ring
    _ = _ := by rw [weight_I z hz0 hz1, weight_GG z hz0 hz1, weight_GL z hz0 hz1, weight_LL z hz0 hz1, weight_C4 z hz0 hz1, weight_C2 z hz0 hz1, weight_C1 z hz0 hz1, weight_C0 z hz0 hz1]
theorem cleared_im (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin 24) :
    scale z * (E (hh z) i j).im =
    (-128*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2)*G i j +
    (576*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)*(1+z^2)^2)*L i j := by
  rw [E_im]
  calc _ = (scale z * (-6/p (hh z)-2+6*(hh z)^2/p (hh z)))*G i j +
    (scale z * (-6*a (hh z)/p (hh z)))*L i j := by ring
    _ = _ := by rw [weight_G z hz0 hz1, weight_L z hz0 hz1]
end CPhysLow074Mode3Rows08_09Clearing240
