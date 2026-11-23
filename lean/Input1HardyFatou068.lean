import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Input1HardyFatou068

theorem lintegral_weighted_sq_le_of_tendsto_Lp
    {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : α → ℝ) (hw : Measurable w)
    (F : ℕ → Lp E 2 μ) (G : Lp E 2 μ) (hF : Tendsto F atTop (𝓝 G))
    (c : ℕ → ℝ) (C : ℝ) (hc : Tendsto c atTop (𝓝 C))
    (hbound : ∀ n, ∫⁻ x, ENNReal.ofReal (‖w x • (F n : α → E) x‖ ^ 2) ∂μ ≤ ENNReal.ofReal (c n)) :
    ∫⁻ x, ENNReal.ofReal (‖w x • (G : α → E) x‖ ^ 2) ∂μ ≤ ENNReal.ofReal C := by
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  have hm (i : ℕ) : AEMeasurable
      (fun x => ENNReal.ofReal (‖w x • (F (ns i) : α → E) x‖ ^ 2)) μ := by
    exact (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (F (ns i)))).norm.aemeasurable.pow_const 2))
  have heq : (fun x => ENNReal.ofReal (‖w x • (G : α → E) x‖ ^ 2)) =ᵐ[μ]
      (fun x => liminf (fun i => ENNReal.ofReal (‖w x • (F (ns i) : α → E) x‖ ^ 2)) atTop) := by
    filter_upwards [hae] with x hx
    exact (ENNReal.continuous_ofReal.tendsto _ |>.comp
      ((tendsto_const_nhds.smul hx).norm.pow 2)).liminf_eq.symm
  calc
    _ = ∫⁻ x, liminf (fun i => ENNReal.ofReal (‖w x • (F (ns i) : α → E) x‖ ^ 2)) atTop ∂μ :=
      lintegral_congr_ae heq
    _ ≤ liminf (fun i => ∫⁻ x, ENNReal.ofReal (‖w x • (F (ns i) : α → E) x‖ ^ 2) ∂μ) atTop :=
      lintegral_liminf_le' hm
    _ ≤ liminf (fun i => ENNReal.ofReal (c (ns i))) atTop :=
      liminf_le_liminf (Eventually.of_forall fun i => hbound (ns i))
    _ = _ := (ENNReal.continuous_ofReal.tendsto C |>.comp (hc.comp hns.tendsto_atTop)).liminf_eq

end Input1HardyFatou068
