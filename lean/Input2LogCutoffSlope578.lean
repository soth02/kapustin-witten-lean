import Input2SlopeEval586
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

namespace Input2LogCutoffSlope578

theorem scalar_bound (C J s d z : ℝ) (hJ : 0 < J) (hs : 0 < s)
    (hC : |d| ≤ C) (hz : |z| ≤ Real.sqrt s) :
    |d * (z / (J * s))| ≤ C / (J * Real.sqrt s) := by
  have hC0 : 0 ≤ C := (abs_nonneg d).trans hC
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hr2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  rw [abs_mul, abs_div, abs_of_pos (mul_pos hJ hs)]
  apply (mul_le_mul hC (div_le_div_of_nonneg_right hz (mul_pos hJ hs).le)
    (by positivity) hC0).trans
  apply le_of_eq
  field_simp
  calc
    C * Real.sqrt s * (J * Real.sqrt s) = C * J * (Real.sqrt s) ^ 2 := by ring
    _ = C * (J * s) := by rw [hr2]; ring

theorem log_cutoff_slope (χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)), χ j x =
      Real.smoothTransition
          ((Real.log (x 0 ^ 2 + x 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) *
        Real.smoothTransition
          (2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) - 1))
    (C : ℝ) (hC : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C)
    (h1 : ∀ t : ℝ, 1 ≤ t → deriv Real.smoothTransition t = 0) :
    ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
      Real.exp (-(4 * ((j : ℝ) + 1))) ≤ x 0 ^ 2 + x 1 ^ 2 →
      |fderiv ℝ (χ j) x ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single i 1))| ≤
        C / (((j : ℝ) + 1) * Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) := by
  intro j x i hs
  rw [Input2SlopeEval586.log_cutoff_fderiv_eval χ hχ h1 j x i hs]
  have hJ : 0 < (j : Real) + 1 := by positivity
  have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := lt_of_lt_of_le (Real.exp_pos _) hs
  have hC0 : 0 <= C := (abs_nonneg _).trans (hC 0)
  have hr2 := Real.sq_sqrt hpos.le
  have hr : 0 <= Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := Real.sqrt_nonneg _
  have hx0 : |x 0| <= Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 1)]
  have hx1 : |x 1| <= Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 0)]
  fin_cases i
  · simpa only [Fin.isValue, reduceIte] using
      scalar_bound C _ _ _ (x 0) hJ hpos (hC _) hx0
  · simpa only [Fin.isValue, reduceIte] using
      scalar_bound C _ _ _ (x 1) hJ hpos (hC _) hx1
  · simp
    positivity


end Input2LogCutoffSlope578
