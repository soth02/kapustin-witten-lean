import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Input2CutoffDCT571

/-- Card INPUT2-P-HD-2 (planner unit input2/575/HD2-CUTOFF-DCT-LEAN): the exact frozen
`STATEMENT.lean` telescope, proved by dominated convergence with bound `‖g x‖ ^ 2`. -/
theorem cutoff_dct {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (g : X → E) (hg : MemLp g 2 μ)
    (χ : ℕ → X → ℝ) (hχm : ∀ j, Measurable (χ j))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => χ j x) atTop (𝓝 1)) :
    Tendsto (fun j => ∫ x, ‖(1 - χ j x) • g x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  -- the dominating function `‖g‖ ^ 2` is integrable because `g ∈ L²`
  have hbound : Integrable (fun x => ‖g x‖ ^ 2) μ := hg.integrable_norm_pow (by norm_num)
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun j x => ‖(1 - χ j x) • g x‖ ^ 2) (f := fun _ => (0 : ℝ))
    (fun x => ‖g x‖ ^ 2) (fun j => ?_) hbound (fun j => ?_) ?_
  · simpa using h
  · -- F_measurable: from `hχm j` and `hg.1`
    exact ((((measurable_const.sub (hχm j)).aestronglyMeasurable).smul hg.1).norm).pow 2
  · -- h_bound: `|1 - χ j x| ≤ 1` from `hχ0`, `hχ1`
    refine Filter.Eventually.of_forall (fun x => ?_)
    have h1 : |1 - χ j x| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hχ0 j x, hχ1 j x]
    have hn : ‖(1 - χ j x) • g x‖ ≤ ‖g x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    have hsq : ‖(1 - χ j x) • g x‖ ^ 2 ≤ ‖g x‖ ^ 2 := by gcongr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hsq
  · -- h_lim: continuity of `t ↦ ‖(1 - t) • g x‖ ^ 2` at `t = 1`
    filter_upwards [hlim] with x hx
    have ht : Tendsto (fun j => ‖(1 - χ j x) • g x‖ ^ 2) atTop
        (𝓝 (‖((1 : ℝ) - 1) • g x‖ ^ 2)) :=
      (((tendsto_const_nhds.sub hx).smul_const (g x)).norm).pow 2
    simpa using ht

end Input2CutoffDCT571
