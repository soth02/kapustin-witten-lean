import Input2CutoffDCT1597
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.Module
import Mathlib.MeasureTheory.Function.LpSpace.Basic

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Input2JoinOperator584

theorem cutoff_operator_limit {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : Measure X)
    (hbridge : ∀ (u v : X → E) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ),
      ‖hu.toLp u - hv.toLp v‖ ^ 2 = ∫ x, ‖u x - v x‖ ^ 2 ∂μ)
    (g : X → E) (hg : MemLp g 2 μ)
    (χ : ℕ → X → ℝ) (hχm : ∀ j, Measurable (χ j))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => χ j x) atTop (𝓝 1))
    (A c : ℕ → X → E) (hA : ∀ j, MemLp (A j) 2 μ)
    (hsplit : ∀ j x, A j x = ((χ j x : ℝ) : ℂ) • g x + c j x)
    (b : ℕ → ℝ) (hc : ∀ j, ∫⁻ x, ENNReal.ofReal (‖c j x‖ ^ 2) ∂μ ≤ ENNReal.ofReal (b j))
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun j => ‖(hA j).toLp (A j) - hg.toLp g‖) atTop (𝓝 0) := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let e : ℕ → X → E := fun j x => (1 - χ j x) • g x
  have he : ∀ j, MemLp (e j) 2 μ := by
    intro j
    refine hg.of_le (((measurable_const.sub (hχm j)).aestronglyMeasurable).smul hg.1) ?_
    filter_upwards [] with x
    change ‖(1 - χ j x) • g x‖ ≤ ‖g x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hχ1 j x])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hχ0 j x])
  have hid : ∀ j x, A j x - g x = -(e j x) + c j x := by
    intro j x
    rw [hsplit j x, Complex.coe_smul]
    dsimp [e]
    rw [sub_smul, one_smul]
    abel
  have hcm : ∀ j, MemLp (c j) 2 μ := by
    intro j
    have hh : c j = fun x => (A j x - g x) + e j x := by
      funext x
      rw [hid j x]
      abel
    rw [hh]
    exact ((hA j).sub hg).add (he j)
  have hci : ∀ j, Integrable (fun x => ‖c j x‖ ^ 2) μ :=
    fun j => (hcm j).integrable_norm_pow (by norm_num)
  have hei : ∀ j, Integrable (fun x => ‖e j x‖ ^ 2) μ :=
    fun j => (he j).integrable_norm_pow (by norm_num)
  have hcR : ∀ j, (∫ x, ‖c j x‖ ^ 2 ∂μ) ≤ max (b j) 0 := by
    intro j
    have hn : 0 ≤ ∫ x, ‖c j x‖ ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
    have hh := hc j
    rw [← ofReal_integral_eq_lintegral_ofReal (hci j)
      (Filter.Eventually.of_forall (fun x => sq_nonneg _))] at hh
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    simpa [ENNReal.toReal_ofReal, hn, ENNReal.toReal_ofReal'] using ht
  have hineq : ∀ j, ‖(hA j).toLp (A j) - hg.toLp g‖ ^ 2 ≤
      2 * (∫ x, ‖e j x‖ ^ 2 ∂μ) + 2 * max (b j) 0 := by
    intro j
    rw [hbridge]
    calc
      (∫ x, ‖A j x - g x‖ ^ 2 ∂μ) ≤
          ∫ x, (2 * ‖e j x‖ ^ 2 + 2 * ‖c j x‖ ^ 2) ∂μ := by
        apply integral_mono (((hA j).sub hg).integrable_norm_pow (by norm_num))
          (((hei j).const_mul 2).add ((hci j).const_mul 2))
        intro x
        change ‖A j x - g x‖ ^ 2 ≤ 2 * ‖e j x‖ ^ 2 + 2 * ‖c j x‖ ^ 2
        rw [hid j x]
        have hn := norm_add_le (-(e j x)) (c j x)
        rw [norm_neg] at hn
        have hz := norm_nonneg (-(e j x) + c j x)
        nlinarith [sq_nonneg (‖e j x‖ - ‖c j x‖)]
      _ = 2 * (∫ x, ‖e j x‖ ^ 2 ∂μ) + 2 * (∫ x, ‖c j x‖ ^ 2 ∂μ) := by
        rw [integral_add ((hei j).const_mul 2) ((hci j).const_mul 2),
          integral_const_mul, integral_const_mul]
      _ ≤ _ := by linarith [hcR j]
  have heL := Input2CutoffDCT571.cutoff_dct μ g hg χ hχm hχ0 hχ1 hlim
  have hmax : Tendsto (fun j => max (b j) 0) atTop (𝓝 0) := by
    simpa using hb.max (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hupper : Tendsto (fun j => 2 * (∫ x, ‖e j x‖ ^ 2 ∂μ) + 2 * max (b j) 0)
      atTop (𝓝 0) := by
    simpa [e] using (heL.const_mul 2).add (hmax.const_mul 2)
  have hs : Tendsto (fun j => ‖(hA j).toLp (A j) - hg.toLp g‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun j => sq_nonneg _) hineq
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh


end Input2JoinOperator584
