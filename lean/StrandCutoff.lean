import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealStrandCutoff216
open scoped ContDiff

noncomputable def cutoff (t : ℝ) : ℝ := Real.smoothTransition (2 - 2 * t)

theorem cutoff_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) cutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem cutoff_left (t : ℝ) (h : t ≤ 1 / 2) : cutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_right (t : ℝ) (h : 1 ≤ t) : cutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutoff_range (t : ℝ) : 0 ≤ cutoff t ∧ cutoff t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

-- Global extrema prove the closed-face derivative claims directly.
theorem cutoff_deriv_off (t : ℝ) (h : t ≤ 1 / 2 ∨ 1 ≤ t) : deriv cutoff t = 0 := by
  rcases h with h | h
  · apply IsLocalMax.deriv_eq_zero
    apply Filter.Eventually.of_forall
    intro x
    rw [cutoff_left t h]
    exact (cutoff_range x).2
  · apply IsLocalMin.deriv_eq_zero
    apply Filter.Eventually.of_forall
    intro x
    rw [cutoff_right t h]
    exact (cutoff_range x).1

theorem strand_cutoff_exists216 :
    ∃ η : ℝ → ℝ, ∃ L : ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) η ∧
      (∀ t : ℝ, t ≤ 1 / 2 → η t = 1) ∧
      (∀ t : ℝ, 1 ≤ t → η t = 0) ∧
      (∀ t : ℝ, 0 ≤ η t ∧ η t ≤ 1) ∧
      (∀ t : ℝ, (t ≤ 1 / 2 ∨ 1 ≤ t) → deriv η t = 0) ∧
      0 ≤ L ∧
      (∀ t : ℝ, HasDerivAt η (deriv η t) t ∧ |deriv η t| ≤ L) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((cutoff_smooth.continuous_deriv (by simp)).continuousOn :
      ContinuousOn (deriv cutoff) (Set.Icc (1 / 2 : ℝ) 1))
  refine ⟨cutoff, max C 0, cutoff_smooth, cutoff_left, cutoff_right,
    cutoff_range, cutoff_deriv_off, le_max_right _ _, ?_⟩
  intro t
  refine ⟨(cutoff_smooth.differentiable (by simp)).differentiableAt.hasDerivAt, ?_⟩
  by_cases h : t ∈ Set.Icc (1 / 2 : ℝ) 1
  · have hb : |deriv cutoff t| ≤ C := by
      simpa only [Real.norm_eq_abs] using hC t h
    exact hb.trans (le_max_left _ _)
  · have ho : t ≤ 1 / 2 ∨ 1 ≤ t := by
      simp only [Set.mem_Icc, not_and_or, not_le] at h
      rcases h with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
    rw [cutoff_deriv_off t ho, abs_zero]
    exact le_max_right _ _

end KerRealStrandCutoff216
