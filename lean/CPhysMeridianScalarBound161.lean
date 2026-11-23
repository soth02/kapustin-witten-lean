import CPhysData
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysMeridianPotentialLowerBound161
open KWCPhys363

theorem height_facts (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    0 < p h ∧ 0 ≤ s h ∧ (s h)^2 = p h ∧ 1 ≤ q h := by
  have hp : 0 < p h := by unfold p; nlinarith
  exact ⟨hp, Real.sqrt_nonneg _, Real.sq_sqrt hp.le, by unfold q; nlinarith [sq_nonneg h]⟩

theorem scalar_coefficient_lower (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    8 * p h + 16 * s h * h < 13 := by
  obtain ⟨hp, hs, hsq, hq⟩ := height_facts h hh0 hh1
  have hunit : (s h)^2 + h^2 = 1 := by unfold p at hsq; linarith
  -- Exact positive-definite quadratic certificate, with no trigonometry.
  have hc := sq_nonneg (5 * s h - 8 * h)
  have hh : 0 < h^2 := sq_pos_of_pos hh0
  nlinarith

theorem denominator_pos (h : ℝ) (hh0 : 0 < h) : 0 < h^2 * (q h)^2 := by
  have hq : 0 < q h := by unfold q; nlinarith [sq_nonneg h]
  exact mul_pos (sq_pos_of_pos hh0) (sq_pos_of_pos hq)

theorem scalar_margin (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    -(8 * p h + 16 * s h * h) ≥ -13 * (q h)^2 := by
  have hb := scalar_coefficient_lower h hh0 hh1
  have hq := (height_facts h hh0 hh1).2.2.2
  nlinarith [sq_nonneg (q h - 1)]

theorem interior_fixture : (0 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 1 := by norm_num
theorem floor_excluded : ¬ (0 : ℝ) < 0 := by norm_num
theorem pole_excluded : ¬ (1 : ℝ) < 1 := by norm_num
theorem floor_values : p 0 = 1 ∧ s 0 = 1 ∧ q 0 = 1 := by norm_num [p, s, q]
theorem pole_values : p 1 = 0 ∧ s 1 = 0 ∧ q 1 = 4 / 3 := by norm_num [p, s, q]
end CPhysMeridianPotentialLowerBound161
