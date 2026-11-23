import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set
namespace Input1PositiveRadialMass015

noncomputable def bump : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

theorem bump_support : Function.support bump ⊆ Icc (1 : ℝ) 2 := by
  intro r hr
  rw [bump.support_eq] at hr
  have h : |r - 3 / 2| < (1 / 2 : ℝ) := by
    simpa [Real.dist_eq, bump] using hr
  rcases abs_lt.mp h with ⟨h1, h2⟩
  constructor <;> linarith

theorem bump_center : bump (3 / 2) = 1 := by
  apply bump.one_of_mem_closedBall
  simp [bump, Metric.mem_closedBall]

theorem weighted_nonneg : ∀ r : ℝ, 0 ≤ r * bump r := by
  intro r
  by_cases h : bump r = 0
  · simp [h]
  · have hr := bump_support h
    exact mul_nonneg (by linarith [hr.1]) bump.nonneg

theorem weighted_integrable : Integrable (fun r : ℝ => r * bump r) (volume : Measure ℝ) := by
  apply (continuous_id.mul bump.continuous).integrable_of_hasCompactSupport
  exact bump.hasCompactSupport.mul_left

theorem weighted_support : Function.support (fun r : ℝ => r * bump r) ⊆ Ioi (0 : ℝ) := by
  intro r hr
  have hb : bump r ≠ 0 := by
    intro hz
    exact hr (by simp [hz])
  have h := bump_support hb
  exact lt_of_lt_of_le (by norm_num) h.1

theorem weighted_center : (3 / 2 : ℝ) * bump (3 / 2) = 3 / 2 := by
  rw [bump_center, mul_one]

theorem positive_mass :
    0 < (∫ r in Ioi (0 : ℝ), r * bump r ∂(volume : Measure ℝ)) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
    by_contra hn
    exact hr (weighted_support hn))]
  apply integral_pos_of_integrable_nonneg_nonzero (x := (3 / 2 : ℝ))
    (continuous_id.mul bump.continuous) weighted_integrable weighted_nonneg
  change (3 / 2 : ℝ) * bump (3 / 2) ≠ 0
  rw [weighted_center]
  norm_num

theorem exists_positive_radial_cutoff :
    ∃ chi : ℝ → ℝ, ContDiff ℝ 1 chi ∧
      Function.support chi ⊆ Icc (1 : ℝ) 2 ∧
      (∀ r : ℝ, 0 ≤ chi r) ∧ chi (3 / 2) = 1 ∧
      Integrable (fun r : ℝ => r * chi r) (volume : Measure ℝ) ∧
      0 < (∫ r in Ioi (0 : ℝ), r * chi r ∂(volume : Measure ℝ)) := by
  exact ⟨bump, bump.contDiff, bump_support, bump.nonneg', bump_center,
    weighted_integrable, positive_mass⟩
end Input1PositiveRadialMass015
