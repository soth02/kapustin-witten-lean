import EndCollarGeometry
import EndLogBounds
import QuantitativeCollarControl

/-! Transfer a supplied uniform root-distance estimate for the actual scalar
deviation to the quantitative end estimate. No scalar PDE or existence input is
discharged; every such estimate remains an explicit hypothesis. -/
noncomputable section
namespace KWEndScalarTransfer
open KWCoordinateLaplacian KWTwoRegionEscape KWEndCollarGeometry
open KWEndLogBounds KWQuantitativeCollarControl

def modelScalar (p : Point) : ℝ :=
  Real.log (p.2.2 * (‖planar p‖^2 + 4*p.2.2^2/3))

def rootDeviation (U : Point → ℝ) (a : ℝ) (p : Point) : ℝ :=
  U p - Real.log (p.2.2 * ‖polynomial a p‖)

def endDifference (U : Point → ℝ) (p : Point) : ℝ := U p - modelScalar p

def transferConstant (C β : ℝ) : ℝ := max (8/3 : ℝ) ((2 : ℝ)^β*C + 16/9)

theorem deviation_identity (U : Point → ℝ) (a : ℝ) (p : Point)
    (hy : 0 < p.2.2) (hz : planar p ≠ 0) (hP : polynomial a p ≠ 0) :
    endDifference U p = rootDeviation U a p +
      Real.log (‖polynomial a p‖ / ‖planar p‖^2) -
      Real.log (1 + 4*p.2.2^2/(3*‖planar p‖^2)) := by
  have hs : 0 < ‖planar p‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hpoly : 0 < ‖polynomial a p‖ := norm_pos_iff.mpr hP
  have hsum : 0 < ‖planar p‖^2 + 4*p.2.2^2/3 := by positivity
  have he : 1 + 4*p.2.2^2/(3*‖planar p‖^2) =
      (‖planar p‖^2 + 4*p.2.2^2/3)/‖planar p‖^2 := by
    field_simp
    ring
  rw [he, Real.log_div (ne_of_gt hsum) (ne_of_gt hs),
    Real.log_div (ne_of_gt hpoly) (ne_of_gt hs)]
  unfold endDifference modelScalar rootDeviation
  rw [Real.log_mul (ne_of_gt hy) (ne_of_gt hsum),
    Real.log_mul (ne_of_gt hy) (ne_of_gt hpoly)]
  ring

theorem quantitative_end_bound (U : Point → ℝ) (a c C β : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C) (hβ : 0 < β) (hβ2 : β ≤ 2)
    (hroot : ∀ q : Point, 0 < q.2.2 → q.2.2 < c * rootDistance a q →
      |rootDeviation U a q| ≤ C * (q.2.2 / rootDistance a q)^β)
    (p : Point) (hr : 4*a ≤ radius p) (hy : 0 < p.2.2)
    (hang : p.2.2 ≤ min (1/2 : ℝ) (c/4) * radius p) :
    |endDifference U p| ≤ transferConstant C β *
      ((a/radius p)^2 + (p.2.2/radius p)^β) := by
  have hrpos : 0 < radius p := by linarith
  have hhalf : p.2.2 ≤ radius p/2 := by
    have hm := mul_le_mul_of_nonneg_right (min_le_left (1/2 : ℝ) (c/4)) hrpos.le
    linarith
  obtain ⟨_,hquad,hlin,hD,hDpos,hz⟩ := exterior_collar_bounds a p ha hr hy.le hhalf
  obtain ⟨hmargin,_,hP⟩ := closed_collar_margin a c p ha hc hr hy hang
  obtain ⟨haratio,hasmall,hyupper⟩ := exterior_ratio_bounds a p ha hr hy.le hhalf
  have hs2 : 0 < ‖planar p‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hsmall : 2*a^2 ≤ ‖planar p‖^2 := by
    have hb := (div_le_iff₀ hs2).mp hasmall
    nlinarith
  have hlogP := (quadratic_ratio_log_control a (planar p) hz hsmall).2
  change |Real.log (‖polynomial a p‖/‖planar p‖^2)| ≤ 2*a^2/‖planar p‖^2 at hlogP
  have hlogPbound : |Real.log (‖polynomial a p‖/‖planar p‖^2)| ≤
      (8/3 : ℝ)*(a/radius p)^2 := by
    have hm := mul_le_mul_of_nonneg_left haratio (by norm_num : (0:ℝ) ≤ 2)
    rw [mul_div_assoc] at hlogP
    linarith only [hlogP,hm]
  have hσ : 0 < p.2.2/radius p := div_pos hy hrpos
  have hσ1 : p.2.2/radius p ≤ 1 := (div_le_iff₀ hrpos).mpr (by linarith)
  have hrpow : (p.2.2/radius p)^2 ≤ (p.2.2/radius p)^β := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge hσ hσ1 hβ2
  have hratio : p.2.2/rootDistance a p ≤ 2*(p.2.2/radius p) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hDpos hrpos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hD hy.le]
  have hpowers := Real.rpow_le_rpow (div_nonneg hy.le hDpos.le) hratio hβ.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hσ.le] at hpowers
  have hV := hroot p hy hmargin
  have hVbound : |rootDeviation U a p| ≤ ((2 : ℝ)^β*C)*(p.2.2/radius p)^β := by
    have hm := mul_le_mul_of_nonneg_left hpowers hC
    nlinarith only [hm,hV]
  have hq : 0 ≤ 4*p.2.2^2/(3*‖planar p‖^2) := by positivity
  have hlogq0 : 0 ≤ Real.log (1 + 4*p.2.2^2/(3*‖planar p‖^2)) :=
    Real.log_nonneg (by linarith)
  have hlogq := Real.log_le_sub_one_of_pos
    (by linarith : 0 < 1 + 4*p.2.2^2/(3*‖planar p‖^2))
  have hlogqbound : |Real.log (1 + 4*p.2.2^2/(3*‖planar p‖^2))| ≤
      (16/9 : ℝ)*(p.2.2/radius p)^β := by
    rw [abs_of_nonneg hlogq0]
    linarith only [hlogq,hyupper,hrpow]
  have hsum : |endDifference U p| ≤ |rootDeviation U a p| +
      |Real.log (‖polynomial a p‖/‖planar p‖^2)| +
      |Real.log (1 + 4*p.2.2^2/(3*‖planar p‖^2))| := by
    rw [deviation_identity U a p hy hz hP]
    have ht := abs_sub_le
      (rootDeviation U a p + Real.log (‖polynomial a p‖/‖planar p‖^2)) 0
      (Real.log (1 + 4*p.2.2^2/(3*‖planar p‖^2)))
    simp only [sub_zero, zero_sub, abs_neg] at ht
    exact le_trans ht (add_le_add_right (abs_add_le _ _) _)
  have hA := mul_le_mul_of_nonneg_right
    (le_max_left (8/3 : ℝ) ((2 : ℝ)^β*C+16/9)) (sq_nonneg (a/radius p))
  have hB := mul_le_mul_of_nonneg_right
    (le_max_right (8/3 : ℝ) ((2 : ℝ)^β*C+16/9)) (Real.rpow_nonneg hσ.le β)
  unfold transferConstant
  nlinarith only [hA,hB,hVbound,hlogPbound,hlogqbound,hsum]

theorem collar_control_from_root_estimate (U : Point → ℝ) (a c C β : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C) (hβ : 0 < β) (hβ2 : β ≤ 2)
    (hroot : ∀ q : Point, 0 < q.2.2 → q.2.2 < c * rootDistance a q →
      |rootDeviation U a q| ≤ C * (q.2.2 / rootDistance a q)^β) :
    CollarControl {p : Point | 0 < p.2.2} (endDifference U) := by
  have hconstant : 0 ≤ transferConstant C β :=
    le_trans (by norm_num : (0:ℝ) ≤ 8/3) (le_max_left _ _)
  apply quantitative_to_collar_control {p : Point | 0 < p.2.2} (endDifference U)
    (transferConstant C β) a β (min (1/2 : ℝ) (c/4)) (4*a)
    hconstant ha.le hβ (lt_min (by norm_num) (by positivity)) (by positivity)
  · intro p hp
    exact hp.le
  · intro p hp hr hang
    exact quantitative_end_bound U a c C β ha hc hC hβ hβ2 hroot p hr.le hp hang

end KWEndScalarTransfer
