import TwoRegionEscape
import Mathlib.Data.Complex.Norm

/-! Actual complex planar coordinates and Euclidean-radius comparisons in the
two-center exterior collar. No scalar estimate or PDE is assumed or proved. -/
noncomputable section
namespace KWEndCollarGeometry
open KWCoordinateLaplacian KWQuadraticPerturbation KWTwoRegionEscape

def planar (p : Point) : ℂ := ⟨p.1, p.2.1⟩

def rootDistance (a : ℝ) (p : Point) : ℝ :=
  min ‖planar p - (a : ℂ)‖ ‖planar p + (a : ℂ)‖

def polynomial (a : ℝ) (p : Point) : ℂ := (planar p)^2 - (a : ℂ)^2

theorem radius_sq_planar (p : Point) :
    (radius p)^2 = ‖planar p‖^2 + p.2.2^2 := by
  have he : (radius p)^2 = normSq p := Real.sq_sqrt (by unfold normSq; positivity)
  rw [he, Complex.sq_norm, Complex.normSq_apply]
  simp only [planar, normSq]
  ring

theorem root_distance_lower (a : ℝ) (p : Point) (ha : 0 ≤ a) :
    ‖planar p‖ - a ≤ rootDistance a p := by
  have hminus := norm_sub_norm_le (planar p) (a : ℂ)
  have hplus := norm_sub_norm_le (planar p) (-(a : ℂ))
  simpa only [rootDistance, le_min_iff, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ha, sub_neg_eq_add] using And.intro hminus hplus

theorem exterior_collar_bounds (a : ℝ) (p : Point) (ha : 0 < a)
    (hr : 4*a ≤ radius p) (hy : 0 ≤ p.2.2) (hang : p.2.2 ≤ radius p / 2) :
    0 < radius p ∧ (3/4 : ℝ)*(radius p)^2 ≤ ‖planar p‖^2 ∧
      (3/4 : ℝ)*radius p ≤ ‖planar p‖ ∧
      radius p/2 ≤ rootDistance a p ∧ 0 < rootDistance a p ∧ planar p ≠ 0 := by
  have hrpos : 0 < radius p := by linarith
  have hs := norm_nonneg (planar p)
  have he := radius_sq_planar p
  have hquad : (3/4 : ℝ)*(radius p)^2 ≤ ‖planar p‖^2 := by nlinarith
  have hlin : (3/4 : ℝ)*radius p ≤ ‖planar p‖ := by nlinarith [sq_nonneg (radius p)]
  have hd := root_distance_lower a p ha.le
  have hdhalf : radius p/2 ≤ rootDistance a p := by linarith
  have hdpos : 0 < rootDistance a p := by linarith
  have hz : planar p ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖planar p‖)
  exact ⟨hrpos,hquad,hlin,hdhalf,hdpos,hz⟩

theorem polynomial_ne_zero (a : ℝ) (p : Point) (hD : 0 < rootDistance a p) :
    polynomial a p ≠ 0 := by
  have hm : planar p - (a : ℂ) ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le hD (min_le_left _ _))
  have hp : planar p + (a : ℂ) ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le hD (min_le_right _ _))
  have he : polynomial a p = (planar p - (a : ℂ))*(planar p + (a : ℂ)) := by
    unfold polynomial
    ring
  rw [he]
  exact mul_ne_zero hm hp

theorem exterior_ratio_bounds (a : ℝ) (p : Point) (ha : 0 < a)
    (hr : 4*a ≤ radius p) (hy : 0 ≤ p.2.2) (hang : p.2.2 ≤ radius p / 2) :
    a^2/‖planar p‖^2 ≤ (4/3 : ℝ)*(a/radius p)^2 ∧
      a^2/‖planar p‖^2 ≤ (1/12 : ℝ) ∧
      4*p.2.2^2/(3*‖planar p‖^2) ≤ (16/9 : ℝ)*(p.2.2/radius p)^2 := by
  obtain ⟨hrpos,hquad,hlin,hD,hDpos,hz⟩ := exterior_collar_bounds a p ha hr hy hang
  have hs : 0 < ‖planar p‖ := norm_pos_iff.mpr hz
  have hs2 : 0 < ‖planar p‖^2 := sq_pos_of_pos hs
  have hr2 : 0 < (radius p)^2 := sq_pos_of_pos hrpos
  have hratio : a^2/‖planar p‖^2 ≤ (4/3 : ℝ)*(a/radius p)^2 := by
    rw [div_pow, ← mul_div_assoc]
    apply (div_le_div_iff₀ hs2 hr2).mpr
    nlinarith [mul_le_mul_of_nonneg_left hquad (sq_nonneg a)]
  have hsmall : a^2/‖planar p‖^2 ≤ (1/12 : ℝ) := by
    apply (div_le_iff₀ hs2).mpr
    nlinarith
  have hheight : 4*p.2.2^2/(3*‖planar p‖^2) ≤ (16/9 : ℝ)*(p.2.2/radius p)^2 := by
    rw [div_pow, ← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity : 0 < 3*‖planar p‖^2) hr2).mpr
    nlinarith [mul_le_mul_of_nonneg_left hquad (sq_nonneg p.2.2)]
  exact ⟨hratio,hsmall,hheight⟩

theorem closed_collar_margin (a c : ℝ) (p : Point) (ha : 0 < a) (hc : 0 < c)
    (hr : 4*a ≤ radius p) (hy : 0 < p.2.2)
    (hang : p.2.2 ≤ min (1/2 : ℝ) (c/4) * radius p) :
    p.2.2 < c * rootDistance a p ∧ planar p ≠ 0 ∧ polynomial a p ≠ 0 := by
  have hrpos : 0 < radius p := by linarith
  have hhalf : p.2.2 ≤ radius p/2 := by
    have he := mul_le_mul_of_nonneg_right (min_le_left (1/2 : ℝ) (c/4)) hrpos.le
    linarith
  obtain ⟨_,_,_,hD,hDpos,hz⟩ := exterior_collar_bounds a p ha hr hy.le hhalf
  have hsmall := mul_le_mul_of_nonneg_right (min_le_right (1/2 : ℝ) (c/4)) hrpos.le
  have hmul := mul_le_mul_of_nonneg_left hD hc.le
  refine ⟨?_,hz,polynomial_ne_zero a p hDpos⟩
  nlinarith

end KWEndCollarGeometry
