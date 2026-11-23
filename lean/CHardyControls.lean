import CHalfLineHardy

/-! # Control: the vanishing boundary conditions are load-bearing

Hardy's inequality is **false** without them.  Exact witness: the constant field
`V ≡ 1` on `[1,2]` has zero derivative but a strictly positive Hardy integral.
A proved mathematical negation, not a failed import.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace KWCHardyControls

open MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

theorem one_le_two : (1:ℝ) ≤ 2 := by norm_num

theorem hne : ∀ x ∈ uIcc (1:ℝ) 2, x ≠ 0 := by
  intro x hx
  rw [uIcc_of_le one_le_two] at hx
  exact ne_of_gt (lt_of_lt_of_le one_pos hx.1)

/-- The Hardy integral of the constant field on `[1,2]` is strictly positive. -/
theorem const_hardy_integral_pos :
    0 < ∫ R in (1:ℝ)..2, ((fun _ : ℝ => (1:ℝ)) R / R) ^ 2 := by
  have hcont : ContinuousOn (fun R : ℝ => ((1:ℝ) / R) ^ 2) (uIcc (1:ℝ) 2) :=
    (continuousOn_const.div continuousOn_id hne).pow 2
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hcont.intervalIntegrable ?_ (by norm_num)
  intro x hx
  have hx0 : (0:ℝ) < x := lt_trans one_pos hx.1
  positivity

/-- **Mathematical rejection.**  Without the vanishing boundary conditions the
Hardy bound fails: the constant field has zero derivative integral but a
strictly positive Hardy integral. -/
theorem hardy_needs_boundary_vanishing :
    ¬ ((∫ R in (1:ℝ)..2, ((fun _ : ℝ => (1:ℝ)) R / R) ^ 2)
        ≤ 4 * ∫ R in (1:ℝ)..2, (deriv (fun _ : ℝ => (1:ℝ)) R) ^ 2) := by
  have hpos := const_hardy_integral_pos
  have hzero : (∫ R in (1:ℝ)..2, (deriv (fun _ : ℝ => (1:ℝ)) R) ^ 2) = 0 := by
    simp [deriv_const]
  rw [hzero, mul_zero]
  exact not_le.mpr hpos

/-- **Positive control (unmutated).**  The genuine hypotheses are satisfiable:
a smooth field vanishing at both ends of a positive interval gives the bound. -/
theorem hardy_applies_to_vanishing_field
    (V : ℝ → ℝ) (hV : ContDiff ℝ (∞ : WithTop ℕ∞) V)
    (hVc : V 1 = 0) (hVd : V 2 = 0) :
    (∫ R in (1:ℝ)..2, (V R / R) ^ 2) ≤ 4 * ∫ R in (1:ℝ)..2, (deriv V R) ^ 2 :=
  KWCHalfLineHardy.hardy hV one_pos one_le_two hVc hVd

end KWCHardyControls
