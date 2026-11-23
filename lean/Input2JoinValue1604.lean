import Input2CutoffDCT1597
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.Module
import Mathlib.MeasureTheory.Function.LpSpace.Basic

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Input2JoinValue584

/-- Informative control (ii) and the one complex-cast / real-smul seam of the card: for a real `c` and `y` in a
complex normed space, `((c : ℝ) : ℂ) • y - y = -((1 - c) • y)`, where the right-hand side uses the real scalar action
`NormedSpace.complexToReal`, the one `Input2CutoffDCT571.cutoff_dct` is applied with. -/
theorem cutoff_smul_sub_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℝ) (y : E) :
    ((c : ℝ) : ℂ) • y - y = -((1 - c) • y) := by
  have h1 : ((c : ℝ) : ℂ) • y = c • y := Complex.coe_smul c y
  have h2 : (1 - c) • y = y - c • y := by rw [sub_smul, one_smul]
  rw [h1, h2, neg_sub]

/-- Card INPUT2-P-HD-JOIN-B (planner unit input2/586/HD-JOIN-B-LEAN): the exact frozen `STATEMENT.lean` telescope.
`hbridge` turns the squared `L²` distance into the integral of `HD-2`, the pointwise seam lemma rewrites the integrand
to `‖(1 - χ j x) • g x‖ ^ 2`, `Input2CutoffDCT571.cutoff_dct` gives the limit `0`, and a square root returns to the
norm. -/
theorem cutoff_value_limit {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : Measure X)
    (hbridge : ∀ (u v : X → E) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ),
      ‖hu.toLp u - hv.toLp v‖ ^ 2 = ∫ x, ‖u x - v x‖ ^ 2 ∂μ)
    (g : X → E) (hg : MemLp g 2 μ)
    (χ : ℕ → X → ℝ) (hχm : ∀ j, Measurable (χ j))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => χ j x) atTop (𝓝 1))
    (hw : ∀ j, MemLp (fun x => ((χ j x : ℝ) : ℂ) • g x) 2 μ) :
    Tendsto (fun j => ‖(hw j).toLp (fun x => ((χ j x : ℝ) : ℂ) • g x) - hg.toLp g‖) atTop (𝓝 0) := by
  -- squared `L²` error = the integral of `HD-2`
  have hsq : ∀ j, ‖(hw j).toLp (fun x => ((χ j x : ℝ) : ℂ) • g x) - hg.toLp g‖ ^ 2
      = ∫ x, ‖(1 - χ j x) • g x‖ ^ 2 ∂μ := by
    intro j
    refine (hbridge _ _ (hw j) hg).trans ?_
    refine integral_congr_ae (ae_of_all μ (fun x => ?_))
    show ‖((χ j x : ℝ) : ℂ) • g x - g x‖ ^ 2 = ‖(1 - χ j x) • g x‖ ^ 2
    rw [cutoff_smul_sub_self (χ j x) (g x), norm_neg]
  -- `HD-2` (accepted): the integral tends to `0`
  have hint : Tendsto (fun j => ∫ x, ‖(1 - χ j x) • g x‖ ^ 2 ∂μ) atTop (𝓝 0) :=
    Input2CutoffDCT571.cutoff_dct μ g hg χ hχm hχ0 hχ1 hlim
  have h2 : Tendsto (fun j => ‖(hw j).toLp (fun x => ((χ j x : ℝ) : ℂ) • g x) - hg.toLp g‖ ^ 2)
      atTop (𝓝 0) :=
    (tendsto_congr hsq).mpr hint
  -- square roots
  have h3 : Tendsto (fun j => Real.sqrt (‖(hw j).toLp (fun x => ((χ j x : ℝ) : ℂ) • g x) - hg.toLp g‖ ^ 2))
      atTop (𝓝 (Real.sqrt 0)) := h2.sqrt
  rw [Real.sqrt_zero] at h3
  have hfin : ∀ j, Real.sqrt (‖(hw j).toLp (fun x => ((χ j x : ℝ) : ℂ) • g x) - hg.toLp g‖ ^ 2)
      = ‖(hw j).toLp (fun x => ((χ j x : ℝ) : ℂ) • g x) - hg.toLp g‖ :=
    fun j => Real.sqrt_sq (norm_nonneg _)
  exact (tendsto_congr hfin).mp h3

end Input2JoinValue584
