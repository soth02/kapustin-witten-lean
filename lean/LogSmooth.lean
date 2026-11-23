import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped ContDiff

namespace Input2LogCutoff573

theorem log_cutoff_smooth (χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)), χ j x =
      Real.smoothTransition
          ((Real.log (x 0 ^ 2 + x 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) *
        Real.smoothTransition
          (2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) - 1)) :
    ∀ j : ℕ, ContDiff ℝ ∞ (χ j) := by
  intro j
  have hs : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2) :=
    (((contDiff_piLp (2 : ENNReal)).mp contDiff_id 0).pow 2).add
      (((contDiff_piLp (2 : ENNReal)).mp contDiff_id 1).pow 2)
  have hb : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) =>
      Real.smoothTransition (2 * Real.exp (4 * ((j : ℝ) + 1)) *
        (x 0 ^ 2 + x 1 ^ 2) - 1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hs).sub contDiff_const)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x 0 ^ 2 + x 1 ^ 2 = 0
  · have he : (0 : ℝ) < 1 / (2 * Real.exp (4 * ((j : ℝ) + 1))) :=
      div_pos zero_lt_one (mul_pos (by norm_num) (Real.exp_pos _))
    have hn : ∀ᶠ y : EuclideanSpace ℝ (Fin 3) in 𝓝 x,
        y 0 ^ 2 + y 1 ^ 2 < 1 / (2 * Real.exp (4 * ((j : ℝ) + 1))) :=
      hs.continuous.continuousAt.eventually (gt_mem_nhds (by simpa [hx] using he))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    rw [hχ]
    have hy' : 2 * Real.exp (4 * ((j : ℝ) + 1)) * (y 0 ^ 2 + y 1 ^ 2) < 1 := by
      have := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.exp_pos _))).mp hy
      nlinarith
    rw [Real.smoothTransition.zero_of_nonpos (by linarith :
      2 * Real.exp (4 * ((j : ℝ) + 1)) * (y 0 ^ 2 + y 1 ^ 2) - 1 ≤ 0), mul_zero]
  · have ha : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) =>
        Real.smoothTransition ((Real.log (y 0 ^ 2 + y 1 ^ 2) +
          4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1)))) x :=
      Real.smoothTransition.contDiffAt.comp x
        (((hs.contDiffAt.log hx).add contDiffAt_const).div_const _)
    have hh : χ j = fun y => Real.smoothTransition
        ((Real.log (y 0 ^ 2 + y 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) *
        Real.smoothTransition (2 * Real.exp (4 * ((j : ℝ) + 1)) *
          (y 0 ^ 2 + y 1 ^ 2) - 1) := funext (hχ j)
    rw [hh]
    exact ha.mul hb.contDiffAt


end Input2LogCutoff573
