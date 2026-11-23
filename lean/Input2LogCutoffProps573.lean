import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

open Filter Topology

namespace Input2LogCutoffProps573

theorem log_cutoff_props (χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)), χ j x =
      Real.smoothTransition
          ((Real.log (x 0 ^ 2 + x 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) *
        Real.smoothTransition
          (2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) - 1)) :
    (∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)), 0 ≤ χ j x) ∧
    (∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)), χ j x ≤ 1) ∧
    (∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)),
      x 0 ^ 2 + x 1 ^ 2 ≤ Real.exp (-(4 * ((j : ℝ) + 1))) / 2 → χ j x = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), 0 < x 0 ^ 2 + x 1 ^ 2 →
      Tendsto (fun j : ℕ => χ j x) atTop (𝓝 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- bounds, lower
    intro j x
    rw [hχ]
    exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · -- bounds, upper
    intro j x
    rw [hχ]
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · -- vanishing near the axis: the second factor has a nonpositive argument
    intro j x hx
    rw [hχ]
    have hE : Real.exp (4 * ((j : ℝ) + 1)) * Real.exp (-(4 * ((j : ℝ) + 1))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpos : 0 < Real.exp (4 * ((j : ℝ) + 1)) := Real.exp_pos _
    have h2 : 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ Real.exp (-(4 * ((j : ℝ) + 1))) := by linarith
    have h3 : Real.exp (4 * ((j : ℝ) + 1)) * (2 * (x 0 ^ 2 + x 1 ^ 2)) ≤ 1 := by
      calc Real.exp (4 * ((j : ℝ) + 1)) * (2 * (x 0 ^ 2 + x 1 ^ 2))
          ≤ Real.exp (4 * ((j : ℝ) + 1)) * Real.exp (-(4 * ((j : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left h2 hpos.le
        _ = 1 := hE
    have hb : 2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) - 1 ≤ 0 := by
      have hr : 2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) =
          Real.exp (4 * ((j : ℝ) + 1)) * (2 * (x 0 ^ 2 + x 1 ^ 2)) := by ring
      rw [hr]
      linarith
    rw [Real.smoothTransition.zero_of_nonpos hb, mul_zero]
  · -- pointwise limit off the axis: the sequence is eventually 1
    intro x hs
    obtain ⟨N, hN⟩ := exists_nat_ge (-(Real.log (x 0 ^ 2 + x 1 ^ 2)) / 2)
    have hev : (fun _ : ℕ => (1 : ℝ)) =ᶠ[atTop] (fun j : ℕ => χ j x) := by
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨N, fun j hj => ?_⟩
      have hjR : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have hL : 0 < (j : ℝ) + 1 := by positivity
      have hkey : 0 ≤ Real.log (x 0 ^ 2 + x 1 ^ 2) + 2 * ((j : ℝ) + 1) := by linarith
      have ha : 1 ≤ (Real.log (x 0 ^ 2 + x 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hexp : 1 ≤ Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) := by
        have he : Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) =
            Real.exp (4 * ((j : ℝ) + 1) + Real.log (x 0 ^ 2 + x 1 ^ 2)) := by
          rw [Real.exp_add, Real.exp_log hs]
        rw [he]
        exact Real.one_le_exp (by linarith)
      have hb : 1 ≤ 2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) - 1 := by
        have hr : 2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) =
            2 * (Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2)) := by ring
        rw [hr]
        linarith
      show (1 : ℝ) = χ j x
      rw [hχ, Real.smoothTransition.one_of_one_le ha, Real.smoothTransition.one_of_one_le hb,
        mul_one]
    exact tendsto_const_nhds.congr' hev

end Input2LogCutoffProps573
