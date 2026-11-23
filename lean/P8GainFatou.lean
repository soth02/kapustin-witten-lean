import P8TruncationLimit
import Mathlib.MeasureTheory.Function.LpSpace.Complete

noncomputable section
set_option autoImplicit false
namespace KWP8Gain
open KWP8Truncation MeasureTheory Filter
open scoped ENNReal Topology

/-- The limit is the very same field U. This lemma removes the truncation only;
its uniform L4 premise is to be supplied by the actual energy estimate. -/
theorem uniform_truncation_L4_implies_L16 {α : Type*} [MeasurableSpace α]
    (mu : Measure α) (U : α→E) (hU : AEStronglyMeasurable U mu)
    (C : ℝ≥0∞) (hC : C<⊤)
    (hb : ∀n : ℕ,eLpNorm (fun p=>H ((n:ℝ)+1) (U p)) 4 mu≤C) :
    MemLp U 16 mu := by
  have hfat := Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n=>(H_smooth ((n:ℝ)+1) (by positivity)).continuous.comp_aestronglyMeasurable hU)
    (fun p=>‖U p‖^4) (Eventually.of_forall fun p=>H_nat_tendsto (U p)) (p:=4)
  have hbound : eLpNorm (fun p=>‖U p‖^4) 4 mu≤C :=
    hfat.trans ((liminf_le_liminf (Eventually.of_forall hb)).trans_eq tendsto_const_nhds.liminf_eq)
  have hid : eLpNorm (fun p=>‖U p‖^4) 4 mu=(eLpNorm U 16 mu)^4 := by
    have hr (x : ℝ) : x^(4:ℝ)=x^(4:ℕ) := Real.rpow_natCast x 4
    simpa only [hr,ENNReal.ofReal_ofNat,ENNReal.rpow_ofNat,
      show (4:ℝ≥0∞)*4=16 by norm_num] using
      (eLpNorm_norm_rpow (μ:=mu) (p:=4) U (q:=4) (by norm_num))
  rw [hid] at hbound
  exact ⟨hU,by simpa using (hbound.trans_lt hC)⟩

end KWP8Gain
