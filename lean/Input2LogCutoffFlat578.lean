import FlatHelpers
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic

set_option autoImplicit false

namespace Input2LogCutoffFlat578

theorem log_cutoff_flat (χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)), χ j x =
      Real.smoothTransition
          ((Real.log (x 0 ^ 2 + x 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) *
        Real.smoothTransition
          (2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) - 1)) :
    ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)),
      (x 0 ^ 2 + x 1 ^ 2 < Real.exp (-(4 * ((j : ℝ) + 1))) ∨
        Real.exp (-(2 * ((j : ℝ) + 1))) < x 0 ^ 2 + x 1 ^ 2) →
      fderiv ℝ (χ j) x = 0 := by
  intro j x hx
  have hJ : 0 < (j : ℝ) + 1 := by positivity
  rcases hx with hl | hu
  · have hopen := isOpen_lt radius_continuous
      (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin 3) =>
        Real.exp (-(4 * ((j : ℝ) + 1)))))
    have heq : χ j =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hl] with y hy
      rw [hχ]
      exact scalar_lower _ _ hJ (add_nonneg (sq_nonneg _) (sq_nonneg _)) hy
    rw [heq.fderiv_eq]
    exact fderiv_const_apply 0
  · have hopen := isOpen_lt
      (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin 3) =>
        Real.exp (-(2 * ((j : ℝ) + 1))))) radius_continuous
    have heq : χ j =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hu] with y hy
      rw [hχ]
      exact scalar_upper _ _ hJ hy
    rw [heq.fderiv_eq]
    exact fderiv_const_apply 1

end Input2LogCutoffFlat578
