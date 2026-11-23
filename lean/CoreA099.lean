/- Packet 099 lane A -- scalar cancellation + sum expansion + abs helpers, plus the two dual-support probe rows -/
import SAll098

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWCoupB099

open KWPhysK2096 KWSparse097

/-- The 24 "cancelling" table entries vanish on the curve `s ^ 2 = 1 - h ^ 2`. -/
theorem cancel099 (h s : ℝ) (hs : s ≠ 0) (hc : s ^ 2 = 1 - h ^ 2) :
    h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := by
  have e : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = (h ^ 3 + h * s ^ 2 - h) / s ^ 3 := by
    field_simp; ring
  rw [e]
  have z : h ^ 3 + h * s ^ 2 - h = 0 := by linear_combination h * hc
  rw [z, zero_div]

/-- Opaque-`f` expansion of a `Fin 24` sum (`Fin.sum_univ_24` does not exist here). -/
theorem sum24 (f : Fin 24 → ℝ) :
    ∑ j : Fin 24, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12
        + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  first
    | (simp [Fin.sum_univ_succ]; done)
    | (simp [Fin.sum_univ_succ]; ring)
    | (simp [Fin.sum_univ_succ]; ac_rfl)

theorem abs_neg2 : |(-(2 : ℝ))| = 2 := by norm_num

theorem abs_pos2 : |((2 : ℝ))| = 2 := by norm_num

theorem abs_neg2s (s : ℝ) (hs : 0 < s) : |(-(2 : ℝ) / s ^ 2)| = 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  rw [neg_div, abs_neg, abs_of_pos hp]

theorem abs_pos2s (s : ℝ) (hs : 0 < s) : |((2 : ℝ) / s ^ 2)| = 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  exact abs_of_pos hp


theorem srow1 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 1 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ j : Fin 24, |Stab097N 1 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ) / s ^ 2)| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 1 j.val h s|)
  rw [e, hcanP, abs_zero, abs_neg2, abs_neg2s s hs]
  linarith

theorem srow22 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 22 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ j : Fin 24, |Stab097N 22 j.val h s| =
      |((0 : ℝ))| + |((2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ))| :=
    sum24 (fun j => |Stab097N 22 j.val h s|)
  rw [e, hcanP, abs_zero, abs_neg2, abs_pos2s s hs]
  linarith

end KWCoupB099
