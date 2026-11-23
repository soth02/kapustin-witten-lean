import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KerRealHeightTail1157

/-- Real upper-height tails for the literal restricted product volume. -/
theorem height_tail_tendsto_zero
    (F : (Fin 3 → ℝ) → ℝ)
    (hF : Integrable F (volume.restrict {z : Fin 3 → ℝ | 0 < z 2})) :
    Tendsto
      (fun a : ℝ => ∫ w in {w : Fin 3 → ℝ | a ≤ w 2}, F w
        ∂(volume.restrict {z : Fin 3 → ℝ | 0 < z 2}))
      atTop (nhds 0) := by
  have hs (a : ℝ) : MeasurableSet {w : Fin 3 → ℝ | a ≤ w 2} :=
    measurableSet_le measurable_const (measurable_pi_apply 2)
  have hm : ∀ᶠ a : ℝ in atTop,
      AEStronglyMeasurable ({w : Fin 3 → ℝ | a ≤ w 2}.indicator F)
        (volume.restrict {z : Fin 3 → ℝ | 0 < z 2}) :=
    Eventually.of_forall (fun a => hF.aestronglyMeasurable.indicator (hs a))
  have hb : ∀ᶠ a : ℝ in atTop,
      ∀ᵐ w ∂(volume.restrict {z : Fin 3 → ℝ | 0 < z 2}),
        ‖{w : Fin 3 → ℝ | a ≤ w 2}.indicator F w‖ ≤ ‖F w‖ := by
    apply Eventually.of_forall
    intro a
    apply Eventually.of_forall
    intro w
    change ‖(if a ≤ w 2 then F w else 0)‖ ≤ ‖F w‖
    by_cases hw : a ≤ w 2
    · simp only [if_pos hw, le_refl]
    · simp only [if_neg hw, norm_zero, norm_nonneg]
  have hl : ∀ᵐ w ∂(volume.restrict {z : Fin 3 → ℝ | 0 < z 2}),
      Tendsto (fun a : ℝ => {w : Fin 3 → ℝ | a ≤ w 2}.indicator F w)
        atTop (nhds (0 : ℝ)) := by
    apply Eventually.of_forall
    intro w
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (w 2)] with a ha
    change 0 = (if a ≤ w 2 then F w else 0)
    rw [if_neg (not_le.mpr ha)]
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun w => ‖F w‖) hm hb hF.norm hl
  simpa only [integral_indicator (hs _), integral_zero] using ht

end KerRealHeightTail1157
