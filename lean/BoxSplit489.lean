import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace Input2HchartHbox489

/-! Module-unique helper subnamespace for job input2-boxtonelli-1439-9bc7f6. -/
namespace BoxSplit489

/-- The literal coordinate form of `MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0`. -/
theorem piFinSuccAbove_zero_apply (y : Fin 3 → ℝ) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0 y = (y 0, fun j : Fin 2 => y j.succ) := by
  rw [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
  refine Prod.ext rfl (funext fun j => ?_)
  simp [Fin.removeNth]

/-- The parameter box splits along the first coordinate. -/
theorem box_eq_preimage :
    {y : Fin 3 → ℝ | 0 < y 0 ∧ y 0 < 1 ∧ y 1 ^ 2 < 1 ∧ -Real.pi < y 2 ∧ y 2 < Real.pi} =
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0 ⁻¹'
        (Set.Ioo (0 : ℝ) 1 ×ˢ {u : Fin 2 → ℝ | u 0 ^ 2 < 1 ∧ -Real.pi < u 1 ∧ u 1 < Real.pi}) := by
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_preimage, piFinSuccAbove_zero_apply, Set.mem_prod,
    Set.mem_Ioo, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  exact and_assoc.symm

/-- The two-dimensional slab is the preimage of an open rectangle under `finTwoArrow`. -/
theorem slab_eq_preimage :
    {u : Fin 2 → ℝ | u 0 ^ 2 < 1 ∧ -Real.pi < u 1 ∧ u 1 < Real.pi} =
      MeasurableEquiv.finTwoArrow ⁻¹' (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
  ext u
  change u 0 ^ 2 < 1 ∧ -Real.pi < u 1 ∧ u 1 < Real.pi ↔
    (-1 < u 0 ∧ u 0 < 1) ∧ (-Real.pi < u 1 ∧ u 1 < Real.pi)
  rw [sq_lt_one_iff_abs_lt_one, abs_lt]

/-- Tonelli on the two-dimensional slab. -/
theorem slab_lintegral (h : ℝ → ℝ → ℝ≥0∞) (hh : Measurable (Function.uncurry h)) :
    ∫⁻ u in {u : Fin 2 → ℝ | u 0 ^ 2 < 1 ∧ -Real.pi < u 1 ∧ u 1 < Real.pi}, h (u 0) (u 1) =
      ∫⁻ b in Set.Ioo (-1 : ℝ) 1, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, h b θ := by
  have hpres : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _) volume volume :=
    volume_preserving_finTwoArrow ℝ
  calc ∫⁻ u in {u : Fin 2 → ℝ | u 0 ^ 2 < 1 ∧ -Real.pi < u 1 ∧ u 1 < Real.pi}, h (u 0) (u 1)
      = ∫⁻ u in MeasurableEquiv.finTwoArrow ⁻¹' (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi),
          Function.uncurry h (MeasurableEquiv.finTwoArrow u) := by
        rw [slab_eq_preimage]; rfl
    _ = ∫⁻ p in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi, Function.uncurry h p :=
        hpres.setLIntegral_comp_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
          (Function.uncurry h) _
    _ = ∫⁻ p, Function.uncurry h p ∂((volume.restrict (Set.Ioo (-1 : ℝ) 1)).prod
          (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
    _ = ∫⁻ b in Set.Ioo (-1 : ℝ) 1, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, h b θ :=
        lintegral_prod _ hh.aemeasurable

end BoxSplit489

theorem box_lintegral_product (h : ℝ → ℝ → ℝ≥0∞) (hh : Measurable (Function.uncurry h)) :
    ∫⁻ y in {y : Fin 3 → ℝ | 0 < y 0 ∧ y 0 < 1 ∧ y 1 ^ 2 < 1 ∧ -Real.pi < y 2 ∧ y 2 < Real.pi},
        ENNReal.ofReal (y 0 ^ 2) * h (y 1) (y 2) =
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2)) *
        ∫⁻ b in Set.Ioo (-1 : ℝ) 1, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, h b θ := by
  have hpres : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hf : AEMeasurable (fun r : ℝ => ENNReal.ofReal (r ^ 2)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((measurable_id.pow_const 2).ennreal_ofReal).aemeasurable
  have hg : AEMeasurable (fun u : Fin 2 → ℝ => h (u 0) (u 1))
      (volume.restrict {u : Fin 2 → ℝ | u 0 ^ 2 < 1 ∧ -Real.pi < u 1 ∧ u 1 < Real.pi}) :=
    (show Measurable (Function.uncurry h ∘ fun u : Fin 2 → ℝ => (u 0, u 1)) from
      hh.comp ((measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2)))).aemeasurable
  calc ∫⁻ y in {y : Fin 3 → ℝ | 0 < y 0 ∧ y 0 < 1 ∧ y 1 ^ 2 < 1 ∧ -Real.pi < y 2 ∧ y 2 < Real.pi},
        ENNReal.ofReal (y 0 ^ 2) * h (y 1) (y 2)
      = ∫⁻ y in MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0 ⁻¹'
            (Set.Ioo (0 : ℝ) 1 ×ˢ {u : Fin 2 → ℝ | u 0 ^ 2 < 1 ∧ -Real.pi < u 1 ∧ u 1 < Real.pi}),
          (fun p : ℝ × (Fin 2 → ℝ) => ENNReal.ofReal (p.1 ^ 2) * h (p.2 0) (p.2 1))
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0 y) := by
        rw [BoxSplit489.box_eq_preimage]
        refine lintegral_congr fun y => ?_
        rw [BoxSplit489.piFinSuccAbove_zero_apply]
        rfl
    _ = ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ
            {u : Fin 2 → ℝ | u 0 ^ 2 < 1 ∧ -Real.pi < u 1 ∧ u 1 < Real.pi},
          ENNReal.ofReal (p.1 ^ 2) * h (p.2 0) (p.2 1) :=
        hpres.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _)
          (fun p : ℝ × (Fin 2 → ℝ) => ENNReal.ofReal (p.1 ^ 2) * h (p.2 0) (p.2 1)) _
    _ = ∫⁻ p, ENNReal.ofReal (p.1 ^ 2) * h (p.2 0) (p.2 1) ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
          (volume.restrict {u : Fin 2 → ℝ | u 0 ^ 2 < 1 ∧ -Real.pi < u 1 ∧ u 1 < Real.pi})) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
    _ = (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2)) *
          ∫⁻ u in {u : Fin 2 → ℝ | u 0 ^ 2 < 1 ∧ -Real.pi < u 1 ∧ u 1 < Real.pi}, h (u 0) (u 1) :=
        lintegral_prod_mul hf hg
    _ = (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2)) *
          ∫⁻ b in Set.Ioo (-1 : ℝ) 1, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, h b θ := by
        rw [BoxSplit489.slab_lintegral h hh]

end Input2HchartHbox489
