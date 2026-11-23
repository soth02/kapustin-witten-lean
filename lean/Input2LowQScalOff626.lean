import Input2B4ShiftEntries601
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option autoImplicit false
namespace Input2LowQScalOff626

theorem q01_deriv (s b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => s*Real.sqrt (1 - t ^ 2)^3/t)
      (-s*Real.sqrt (1 - b ^ 2)*(2*b^2+1)/b^2) b := by
  have hd := Input2B4ShiftEntries601.rho_hasDerivAt b hb
  have hb0 := ne_of_gt hb.1
  have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos b hb)
  have hrs := Input2B4ShiftEntries601.rho_sq b hb
  convert (((hd.pow 3).const_mul s).div (hasDerivAt_id b) hb0) using 1
  dsimp
  field_simp [hb0, hr0]
  ring_nf
  rw [show Real.sqrt (1-b^2)^4 = (1-b^2)^2 by rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hrs], hrs]
  ring

theorem q23_deriv (s b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => -s*Real.sqrt (1 - t ^ 2)^3/t)
      (s*Real.sqrt (1 - b ^ 2)*(2*b^2+1)/b^2) b := by
  have hd := Input2B4ShiftEntries601.rho_hasDerivAt b hb
  have hb0 := ne_of_gt hb.1
  have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos b hb)
  have hrs := Input2B4ShiftEntries601.rho_sq b hb
  convert (((hd.pow 3).const_mul (-s)).div (hasDerivAt_id b) hb0) using 1
  dsimp
  field_simp [hb0, hr0]
  ring_nf
  rw [show Real.sqrt (1-b^2)^4 = (1-b^2)^2 by rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hrs], hrs]
  ring

theorem q02_deriv (k b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)*(k+1/2))
      (-(b/Real.sqrt (1 - b ^ 2))*(k+1/2)) b := by
  exact (Input2B4ShiftEntries601.rho_hasDerivAt b hb).mul_const (k+1/2)

theorem q13_deriv (k b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)*(k-1/2))
      (-(b/Real.sqrt (1 - b ^ 2))*(k-1/2)) b := by
  exact (Input2B4ShiftEntries601.rho_hasDerivAt b hb).mul_const (k-1/2)

theorem q03_deriv (s b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => -s*Real.sqrt (1 - t ^ 2)^2) (2*s*b) b := by
  have hd := Input2B4ShiftEntries601.rho_hasDerivAt b hb
  have hb0 := ne_of_gt hb.1
  have hr0 := ne_of_gt (Input2B4ShiftEntries601.rho_pos b hb)
  have hrs := Input2B4ShiftEntries601.rho_sq b hb
  convert ((hd.pow 2).const_mul (-s)) using 1
  dsimp
  field_simp [hb0, hr0]
  ring_nf

end Input2LowQScalOff626
