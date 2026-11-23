import Input2B4ShiftEntries601
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option autoImplicit false
namespace Input2LowQScalDiag626

theorem q00_deriv (k b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => (k-2)*t-Real.sqrt (1 - t ^ 2)^2/(2*t)) (k-3/2+1/(2*b^2)) b := by
  have hd := Input2B4ShiftEntries601.rho_hasDerivAt b hb
  have hb0 := ne_of_gt hb.1
  have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos b hb)
  have hrs := Input2B4ShiftEntries601.rho_sq b hb
  convert (((hasDerivAt_id b).const_mul (k-2)).sub ((hd.pow 2).div ((hasDerivAt_id b).const_mul 2) (mul_ne_zero (by norm_num) hb0))) using 1
  dsimp
  field_simp [hb0, hr0]
  ring_nf
  rw [show Real.sqrt (1-b^2)^3 = (1-b^2)*Real.sqrt (1-b^2) by rw [pow_succ, hrs]]
  ring

theorem q11_deriv (k b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => (k-1)*t+Real.sqrt (1 - t ^ 2)^2/(2*t)) (k-3/2-1/(2*b^2)) b := by
  have hd := Input2B4ShiftEntries601.rho_hasDerivAt b hb
  have hb0 := ne_of_gt hb.1
  have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos b hb)
  have hrs := Input2B4ShiftEntries601.rho_sq b hb
  convert (((hasDerivAt_id b).const_mul (k-1)).add ((hd.pow 2).div ((hasDerivAt_id b).const_mul 2) (mul_ne_zero (by norm_num) hb0))) using 1
  dsimp
  field_simp [hb0, hr0]
  ring_nf
  rw [show Real.sqrt (1-b^2)^3 = (1-b^2)*Real.sqrt (1-b^2) by rw [pow_succ, hrs]]
  ring

theorem q22_deriv (k b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => -(k-1)*t+3*Real.sqrt (1 - t ^ 2)^2/(2*t)) (-k-1/2-3/(2*b^2)) b := by
  have hd := Input2B4ShiftEntries601.rho_hasDerivAt b hb
  have hb0 := ne_of_gt hb.1
  have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos b hb)
  have hrs := Input2B4ShiftEntries601.rho_sq b hb
  convert (((hasDerivAt_id b).const_mul (-(k-1))).add (((hd.pow 2).const_mul 3).div ((hasDerivAt_id b).const_mul 2) (mul_ne_zero (by norm_num) hb0))) using 1
  dsimp
  field_simp [hb0, hr0]
  ring_nf
  rw [show Real.sqrt (1-b^2)^3 = (1-b^2)*Real.sqrt (1-b^2) by rw [pow_succ, hrs]]
  ring

theorem q33_deriv (k b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => -k*t+Real.sqrt (1 - t ^ 2)^2/(2*t)) (-k-1/2-1/(2*b^2)) b := by
  have hd := Input2B4ShiftEntries601.rho_hasDerivAt b hb
  have hb0 := ne_of_gt hb.1
  have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos b hb)
  have hrs := Input2B4ShiftEntries601.rho_sq b hb
  convert (((hasDerivAt_id b).const_mul (-k)).add ((hd.pow 2).div ((hasDerivAt_id b).const_mul 2) (mul_ne_zero (by norm_num) hb0))) using 1
  dsimp
  field_simp [hb0, hr0]
  ring_nf
  rw [show Real.sqrt (1-b^2)^3 = (1-b^2)*Real.sqrt (1-b^2) by rw [pow_succ, hrs]]
  ring

end Input2LowQScalDiag626
