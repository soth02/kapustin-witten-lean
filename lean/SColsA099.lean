/- Packet 099 lane A -- all 24 absolute column-sum bounds for the frozen S table -/
import CoreA099

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWCoupB099

open KWPhysK2096 KWSparse097

theorem scol0 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 0 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ i : Fin 24, |Stab097N i.val 0 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 0 h s|)
  rw [e, hcanN, abs_zero, abs_pos2s s hs]
  linarith

theorem scol1 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 1 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ i : Fin 24, |Stab097N i.val 1 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ) / s ^ 2)| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 1 h s|)
  rw [e, hcanN, abs_zero, abs_pos2, abs_pos2s s hs]
  linarith

theorem scol2 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 2 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ i : Fin 24, |Stab097N i.val 2 h s| =
      |((0 : ℝ))| + |(-(2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ) / s ^ 2)| :=
    sum24 (fun i => |Stab097N i.val 2 h s|)
  rw [e, hcanN, abs_zero, abs_neg2, abs_pos2s s hs]
  linarith

theorem scol3 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 3 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ i : Fin 24, |Stab097N i.val 3 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 3 h s|)
  rw [e, hcanP, abs_zero]
  linarith

theorem scol4 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 4 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ i : Fin 24, |Stab097N i.val 4 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 4 h s|)
  rw [e, hcanP, abs_zero, abs_pos2]
  linarith

theorem scol5 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 5 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ i : Fin 24, |Stab097N i.val 5 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 5 h s|)
  rw [e, hcanP, abs_zero, abs_neg2]
  linarith

theorem scol6 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 6 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ i : Fin 24, |Stab097N i.val 6 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 6 h s|)
  rw [e, hcanP, abs_zero]
  linarith

theorem scol7 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 7 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ i : Fin 24, |Stab097N i.val 7 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 7 h s|)
  rw [e, hcanP, abs_zero, abs_pos2]
  linarith

theorem scol8 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 8 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ i : Fin 24, |Stab097N i.val 8 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 8 h s|)
  rw [e, hcanP, abs_zero, abs_neg2]
  linarith

theorem scol9 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 9 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ i : Fin 24, |Stab097N i.val 9 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 9 h s|)
  rw [e, hcanN, abs_zero, abs_neg2s s hs]
  linarith

theorem scol10 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 10 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ i : Fin 24, |Stab097N i.val 10 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 10 h s|)
  rw [e, hcanN, abs_zero, abs_pos2, abs_neg2s s hs]
  linarith

theorem scol11 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 11 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ i : Fin 24, |Stab097N i.val 11 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |(-(2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 11 h s|)
  rw [e, hcanN, abs_zero, abs_neg2, abs_neg2s s hs]
  linarith

theorem scol12 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 12 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ i : Fin 24, |Stab097N i.val 12 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 12 h s|)
  rw [e, hcanN, abs_zero, abs_pos2s s hs]
  linarith

theorem scol13 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 13 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ i : Fin 24, |Stab097N i.val 13 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 13 h s|)
  rw [e, hcanN, abs_zero, abs_pos2, abs_pos2s s hs]
  linarith

theorem scol14 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 14 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ i : Fin 24, |Stab097N i.val 14 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |(-(2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 14 h s|)
  rw [e, hcanN, abs_zero, abs_neg2, abs_pos2s s hs]
  linarith

theorem scol15 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 15 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ i : Fin 24, |Stab097N i.val 15 h s| =
      |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 15 h s|)
  rw [e, hcanP, abs_zero]
  linarith

theorem scol16 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 16 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ i : Fin 24, |Stab097N i.val 16 h s| =
      |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 16 h s|)
  rw [e, hcanP, abs_zero, abs_pos2]
  linarith

theorem scol17 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 17 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ i : Fin 24, |Stab097N i.val 17 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 17 h s|)
  rw [e, hcanP, abs_zero, abs_neg2]
  linarith

theorem scol18 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 18 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ i : Fin 24, |Stab097N i.val 18 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 18 h s|)
  rw [e, hcanP, abs_zero]
  linarith

theorem scol19 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 19 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ i : Fin 24, |Stab097N i.val 19 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 19 h s|)
  rw [e, hcanP, abs_zero, abs_pos2]
  linarith

theorem scol20 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 20 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have e : ∑ i : Fin 24, |Stab097N i.val 20 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(h ^ 3 / s ^ 3 + h / s - h / s ^ 3)| :=
    sum24 (fun i => |Stab097N i.val 20 h s|)
  rw [e, hcanP, abs_zero, abs_neg2]
  linarith

theorem scol21 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 21 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ i : Fin 24, |Stab097N i.val 21 h s| =
      |(-(2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 21 h s|)
  rw [e, hcanN, abs_zero, abs_neg2s s hs]
  linarith

theorem scol22 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 22 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ i : Fin 24, |Stab097N i.val 22 h s| =
      |((0 : ℝ))| + |(-(2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((2 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 22 h s|)
  rw [e, hcanN, abs_zero, abs_pos2, abs_neg2s s hs]
  linarith

theorem scol23 (h s : ℝ) (hs : 0 < s) (hc : s ^ 2 = 1 - h ^ 2) :
    ∑ i : Fin 24, |Stab097N i.val 23 h s| ≤ 2 + 2 / s ^ 2 := by
  have hp : (0 : ℝ) < 2 / s ^ 2 := by positivity
  have hcanP : h ^ 3 / s ^ 3 + h / s - h / s ^ 3 = 0 := cancel099 h s (ne_of_gt hs) hc
  have hcanN : -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 = 0 := by linear_combination -hcanP
  have e : ∑ i : Fin 24, |Stab097N i.val 23 h s| =
      |((0 : ℝ))| + |((0 : ℝ))| + |(-(2 : ℝ) / s ^ 2)| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |((0 : ℝ))| + |(-h ^ 3 / s ^ 3 - h / s + h / s ^ 3)| + |((0 : ℝ))| + |(-(2 : ℝ))| + |((0 : ℝ))| :=
    sum24 (fun i => |Stab097N i.val 23 h s|)
  rw [e, hcanN, abs_zero, abs_neg2, abs_neg2s s hs]
  linarith

end KWCoupB099
