import Input1ConeWeakLift
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 Filter Set MeasureTheory
open scoped Topology ENNReal
namespace Input1ConeWeakLift

/-- Compactly testing a local L² graph limit by an operator-valued continuous coefficient. -/
theorem compact_pair_limit (K : Set Space) (hK : IsCompact K) (C : Space → V →L[ℝ] V)
    (hC : ContinuousOn C K) (F : Space → V) (Fn : ℕ → Space → V)
    (hf : MemLp F 2 (volume.restrict K)) (hn : ∀ n, MemLp (Fn n) 2 (volume.restrict K))
    (ht : Tendsto (fun n => eLpNorm (fun x => Fn n x - F x) 2 (volume.restrict K)) atTop (𝓝 0)) :
    IntegrableOn (fun x => C x (F x)) K volume ∧
    Tendsto (fun n => ∫ x in K, C x (Fn n x)) atTop (𝓝 (∫ x in K, C x (F x))) := by
  let μ : Measure Space := volume.restrict K
  haveI : IsFiniteMeasure μ := ⟨by simpa [μ] using (hK.measure_lt_top (μ := volume))⟩
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hC
  have hbound (g : Space → V) : ∀ᵐ x ∂μ, ‖C x (g x)‖ ≤ B * ‖g x‖ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Space)) hK.measurableSet] with x hx
    exact (C x).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _))
  have hcmeas : AEStronglyMeasurable C μ := hC.aestronglyMeasurable hK.measurableSet
  have hev : Continuous (fun p : (V →L[ℝ] V) × V => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hint (g : Space → V) (hg : MemLp g 2 μ) : Integrable (fun x => C x (g x)) μ :=
    ((hg.integrable (by norm_num)).norm.const_mul B).mono'
      (hev.comp_aestronglyMeasurable (hcmeas.prodMk hg.1)) (hbound g)
  refine ⟨hint F hf, tendsto_integral_of_L1 _ (hint F hf) (Eventually.of_forall (fun n => hint _ (hn n))) ?_⟩
  let c := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hcfin : c ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top μ univ)).ne
  have ht' := ENNReal.Tendsto.mul_const ht (Or.inr hcfin)
  have ht'' := ENNReal.Tendsto.const_mul ht' (Or.inr (ENNReal.ofReal_ne_top (r := B)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (0 : ℝ≥0∞))
    tendsto_const_nhds (by simpa only [zero_mul,mul_zero] using ht'') (fun _ => zero_le _) 
  intro n
  dsimp only
  rw [← eLpNorm_one_eq_lintegral_enorm (f := fun x => C x (Fn n x) - C x (F x))]
  have hb' : ∀ᵐ x ∂μ, ‖C x (Fn n x) - C x (F x)‖ ≤ B * ‖Fn n x - F x‖ := by
    simpa only [← map_sub] using hbound (fun x => Fn n x - F x)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hb' 1).trans (mul_le_mul_left' ?_ _)
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2) ((hn n).sub hf).1

end Input1ConeWeakLift
#print axioms Input1ConeWeakLift.compact_pair_limit
