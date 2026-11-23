import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Group.Bounded

set_option autoImplicit false

namespace Input2TauDeriv578

/-- Second clause helper: on `(-∞, 0]` every point is a global (hence local) minimum of
`Real.smoothTransition` (value `0`, and `0 ≤ smoothTransition y` for all `y`). -/
theorem tau_deriv_zero_of_nonpos (x : ℝ) (hx : x ≤ 0) :
    deriv Real.smoothTransition x = 0 := by
  apply IsLocalMin.deriv_eq_zero
  refine Filter.Eventually.of_forall (fun y => ?_)
  show Real.smoothTransition x ≤ Real.smoothTransition y
  rw [Real.smoothTransition.zero_of_nonpos hx]
  exact Real.smoothTransition.nonneg y

/-- Third clause helper: on `[1, ∞)` every point is a global (hence local) maximum of
`Real.smoothTransition` (value `1`, and `smoothTransition y ≤ 1` for all `y`). -/
theorem tau_deriv_zero_of_one_le (x : ℝ) (hx : 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  apply IsLocalMax.deriv_eq_zero
  refine Filter.Eventually.of_forall (fun y => ?_)
  show Real.smoothTransition y ≤ Real.smoothTransition x
  rw [Real.smoothTransition.one_of_one_le hx]
  exact Real.smoothTransition.le_one y

/-- `deriv Real.smoothTransition` is continuous (`smoothTransition` is `C^1`). -/
theorem tau_deriv_continuous : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)

/-- First clause helper: a uniform bound, from compactness of `[0,1]` and vanishing off it. -/
theorem tau_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C := by
  obtain ⟨C0, hC0⟩ := IsCompact.exists_bound_of_continuousOn (f := deriv Real.smoothTransition)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) tau_deriv_continuous.continuousOn
  refine ⟨max C0 0, le_max_right _ _, fun x => ?_⟩
  by_cases h0 : x ≤ 0
  · rw [tau_deriv_zero_of_nonpos x h0, abs_zero]
    exact le_max_right _ _
  by_cases h1 : 1 ≤ x
  · rw [tau_deriv_zero_of_one_le x h1, abs_zero]
    exact le_max_right _ _
  push_neg at h0 h1
  have hb : ‖deriv Real.smoothTransition x‖ ≤ C0 := hC0 x ⟨h0.le, h1.le⟩
  rw [Real.norm_eq_abs] at hb
  exact hb.trans (le_max_left _ _)

theorem tau_deriv :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C) ∧
    (∀ x : ℝ, x ≤ 0 → deriv Real.smoothTransition x = 0) ∧
    (∀ x : ℝ, 1 ≤ x → deriv Real.smoothTransition x = 0) :=
  ⟨tau_deriv_bound, tau_deriv_zero_of_nonpos, tau_deriv_zero_of_one_le⟩

end Input2TauDeriv578
