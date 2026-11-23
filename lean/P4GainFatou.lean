import P4TruncationLimit
import Mathlib.MeasureTheory.Function.LpSpace.Complete

noncomputable section
set_option autoImplicit false
namespace KWP4Gain
open KWP4Truncation MeasureTheory Filter
open scoped ENNReal Topology

theorem H_nat_tendsto (z : E) :
    Tendsto (fun n : ℕ=>H ((n:ℝ)+1) z) atTop (𝓝 (‖z‖^2)) := by
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp (H_sq_nat_tendsto z)
  have hp (n : ℕ) : 0≤H ((n:ℝ)+1) z := by unfold H;positivity
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_of_nonneg (hp _),
    show ‖z‖^4=(‖z‖^2)^2 by ring,abs_of_nonneg (sq_nonneg ‖z‖)] using ht

/-- The limit is the very same field U. This lemma removes the truncation only;
its uniform L4 premise is to be supplied by the actual energy estimate. -/
theorem uniform_truncation_L4_implies_L8 {α : Type*} [MeasurableSpace α]
    (mu : Measure α) (U : α→E) (hU : AEStronglyMeasurable U mu)
    (C : ℝ≥0∞) (hC : C<⊤)
    (hb : ∀n : ℕ,eLpNorm (fun p=>H ((n:ℝ)+1) (U p)) 4 mu≤C) :
    MemLp U 8 mu := by
  have hfat := Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n=>(H_smooth ((n:ℝ)+1) (by positivity)).continuous.comp_aestronglyMeasurable hU)
    (fun p=>‖U p‖^2) (Eventually.of_forall fun p=>H_nat_tendsto (U p)) (p:=4)
  have hbound : eLpNorm (fun p=>‖U p‖^2) 4 mu≤C :=
    hfat.trans ((liminf_le_liminf (Eventually.of_forall hb)).trans_eq tendsto_const_nhds.liminf_eq)
  have hid : eLpNorm (fun p=>‖U p‖^2) 4 mu=(eLpNorm U 8 mu)^2 := by
    simpa only [Real.rpow_two,ENNReal.ofReal_ofNat,ENNReal.rpow_two,
      show (4:ℝ≥0∞)*2=8 by norm_num] using
      (eLpNorm_norm_rpow (μ:=mu) (p:=4) U (q:=2) (by norm_num))
  rw [hid] at hbound
  exact ⟨hU,by simpa using (hbound.trans_lt hC)⟩

end KWP4Gain
