import Input2B4ShiftEntries601
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option autoImplicit false
namespace Input2LowQScalCont626

theorem c00 (k : ℝ) :
    ContinuousOn (fun t : ℝ => k-3/2+1/(2*t^2)) (Set.Ioo (0 : ℝ) 1) := by
  intro b hb
  have hb0 := ne_of_gt hb.1
  have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos b hb)
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

theorem c11 (k : ℝ) :
    ContinuousOn (fun t : ℝ => k-3/2-1/(2*t^2)) (Set.Ioo (0 : ℝ) 1) := by
  intro b hb
  have hb0 := ne_of_gt hb.1
  have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos b hb)
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

theorem c22 (k : ℝ) :
    ContinuousOn (fun t : ℝ => -k-1/2-3/(2*t^2)) (Set.Ioo (0 : ℝ) 1) := by
  intro b hb
  have hb0 := ne_of_gt hb.1
  have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos b hb)
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

theorem c33 (k : ℝ) :
    ContinuousOn (fun t : ℝ => -k-1/2-1/(2*t^2)) (Set.Ioo (0 : ℝ) 1) := by
  intro b hb
  have hb0 := ne_of_gt hb.1
  have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos b hb)
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

theorem c01 (s : ℝ) :
    ContinuousOn (fun t : ℝ => -s*Real.sqrt (1 - t ^ 2)*(2*t^2+1)/t^2) (Set.Ioo (0 : ℝ) 1) := by
  intro b hb
  have hb0 := ne_of_gt hb.1
  have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos b hb)
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

theorem c23 (s : ℝ) :
    ContinuousOn (fun t : ℝ => s*Real.sqrt (1 - t ^ 2)*(2*t^2+1)/t^2) (Set.Ioo (0 : ℝ) 1) := by
  intro b hb
  have hb0 := ne_of_gt hb.1
  have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos b hb)
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

theorem c02 (k : ℝ) :
    ContinuousOn (fun t : ℝ => -(t/Real.sqrt (1 - t ^ 2))*(k+1/2)) (Set.Ioo (0 : ℝ) 1) := by
  intro b hb
  have hb0 := ne_of_gt hb.1
  have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos b hb)
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

theorem c13 (k : ℝ) :
    ContinuousOn (fun t : ℝ => -(t/Real.sqrt (1 - t ^ 2))*(k-1/2)) (Set.Ioo (0 : ℝ) 1) := by
  intro b hb
  have hb0 := ne_of_gt hb.1
  have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos b hb)
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

theorem c03 (s : ℝ) :
    ContinuousOn (fun t : ℝ => 2*s*t) (Set.Ioo (0 : ℝ) 1) := by
  intro b hb
  have hb0 := ne_of_gt hb.1
  have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos b hb)
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

end Input2LowQScalCont626
