/- Packet 099 lane A -- all 24 absolute row-sum bounds for the frozen S table -/
import CoreA099

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWCoupB099

open KWPhysK2096 KWSparse097

theorem srow0 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 0 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ j : Fin 24, |Stab097N 0 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 0 j.val h s|)
  rw [e, hcanP, abs_zero, abs_neg2s s hs]
  linarith

theorem srow2 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 2 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ j : Fin 24, |Stab097N 2 j.val h s| =
      |((0 : ℝ))| + |((2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ) / s ^ 2)| :=
    sum24 (fun j => |Stab097N 2 j.val h s|)
  rw [e, hcanP, abs_zero, abs_pos2, abs_neg2s s hs]
  linarith

theorem srow3 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 3 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ j : Fin 24, |Stab097N 3 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 3 j.val h s|)
  rw [e, hcanN, abs_zero]
  linarith

theorem srow4 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 4 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ j : Fin 24, |Stab097N 4 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 4 j.val h s|)
  rw [e, hcanN, abs_zero, abs_neg2]
  linarith

theorem srow5 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 5 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ j : Fin 24, |Stab097N 5 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 5 j.val h s|)
  rw [e, hcanN, abs_zero, abs_pos2]
  linarith

theorem srow6 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 6 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ j : Fin 24, |Stab097N 6 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 6 j.val h s|)
  rw [e, hcanN, abs_zero]
  linarith

theorem srow7 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 7 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ j : Fin 24, |Stab097N 7 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 7 j.val h s|)
  rw [e, hcanN, abs_zero, abs_neg2]
  linarith

theorem srow8 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 8 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ j : Fin 24, |Stab097N 8 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 8 j.val h s|)
  rw [e, hcanN, abs_zero, abs_pos2]
  linarith

theorem srow9 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 9 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ j : Fin 24, |Stab097N 9 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 9 j.val h s|)
  rw [e, hcanP, abs_zero, abs_pos2s s hs]
  linarith

theorem srow10 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 10 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ j : Fin 24, |Stab097N 10 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 10 j.val h s|)
  rw [e, hcanP, abs_zero, abs_neg2, abs_pos2s s hs]
  linarith

theorem srow11 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 11 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ j : Fin 24, |Stab097N 11 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 11 j.val h s|)
  rw [e, hcanP, abs_zero, abs_pos2, abs_pos2s s hs]
  linarith

theorem srow12 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 12 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ j : Fin 24, |Stab097N 12 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 12 j.val h s|)
  rw [e, hcanP, abs_zero, abs_neg2s s hs]
  linarith

theorem srow13 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 13 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ j : Fin 24, |Stab097N 13 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 13 j.val h s|)
  rw [e, hcanP, abs_zero, abs_neg2, abs_neg2s s hs]
  linarith

theorem srow14 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 14 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ j : Fin 24, |Stab097N 14 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 14 j.val h s|)
  rw [e, hcanP, abs_zero, abs_pos2, abs_neg2s s hs]
  linarith

theorem srow15 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 15 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ j : Fin 24, |Stab097N 15 j.val h s| =
      |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 15 j.val h s|)
  rw [e, hcanN, abs_zero]
  linarith

theorem srow16 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 16 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ j : Fin 24, |Stab097N 16 j.val h s| =
      |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 16 j.val h s|)
  rw [e, hcanN, abs_zero, abs_neg2]
  linarith

theorem srow17 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 17 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ j : Fin 24, |Stab097N 17 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 17 j.val h s|)
  rw [e, hcanN, abs_zero, abs_pos2]
  linarith

theorem srow18 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 18 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ j : Fin 24, |Stab097N 18 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 18 j.val h s|)
  rw [e, hcanN, abs_zero]
  linarith

theorem srow19 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 19 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ j : Fin 24, |Stab097N 19 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 19 j.val h s|)
  rw [e, hcanN, abs_zero, abs_neg2]
  linarith

theorem srow20 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 20 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ j : Fin 24, |Stab097N 20 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| :=
    sum24 (fun j => |Stab097N 20 j.val h s|)
  rw [e, hcanN, abs_zero, abs_pos2]
  linarith

theorem srow21 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 21 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ j : Fin 24, |Stab097N 21 j.val h s| =
      |((2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 21 j.val h s|)
  rw [e, hcanP, abs_zero, abs_pos2s s hs]
  linarith

theorem srow23 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ j : Fin 24, |Stab097N 23 j.val h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ j : Fin 24, |Stab097N 23 j.val h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((2 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun j => |Stab097N 23 j.val h s|)
  rw [e, hcanP, abs_zero, abs_pos2, abs_pos2s s hs]
  linarith

end KWCoupB099
