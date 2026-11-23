import Definitions608R277
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.CompactOpen
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Input2FullVolumeL2TranslationContinuity063
open KWSeamm280 KWSzaHtail258

theorem translation_memLp_and_isometry (g : X3 → CValue)
    (hg : MemLp g 2 (volume : Measure X3)) (z : X3) :
    MemLp (fun x => g (x - z)) 2 (volume : Measure X3) ∧
      eLpNorm (fun x => g (x - z)) 2 (volume : Measure X3) =
        eLpNorm g 2 (volume : Measure X3) := by
  have hmp : MeasurePreserving (fun x : X3 => x - z) volume volume :=
    measurePreserving_sub_right volume z
  exact ⟨hg.comp_measurePreserving hmp, eLpNorm_comp_measurePreserving hg.1 hmp⟩

theorem translation_tendsto_zero (g : X3 → CValue)
    (hg : MemLp g 2 (volume : Measure X3)) :
    Tendsto
      (fun z : X3 => eLpNorm (fun x => g (x - z) - g x) 2
        (volume : Measure X3))
      (𝓝 (0 : X3)) (𝓝 (0 : ℝ≥0∞)) := by
  -- the jointly continuous map `(z, x) ↦ x - z`, curried into `X3 → C(X3, X3)`
  let F : C(X3 × X3, X3) := ⟨fun q => q.2 - q.1, continuous_snd.sub continuous_fst⟩
  let h : X3 → C(X3, X3) := F.curry
  have hh : Continuous h := F.curry.continuous
  have hm : ∀ z, MeasurePreserving (h z) (volume : Measure X3) volume := fun z =>
    measurePreserving_sub_right volume z
  let G : Lp CValue 2 (volume : Measure X3) := hg.toLp g
  have hc : Continuous (fun z => Lp.compMeasurePreserving (h z) (hm z) G) :=
    Continuous.compMeasurePreservingLp continuous_const hh hm (by norm_num)
  -- at `z = 0` the translate is `G` itself
  have h0 : Lp.compMeasurePreserving (h 0) (hm 0) G = G := by
    refine Lp.ext ((Lp.coeFn_compMeasurePreserving G (hm 0)).trans ?_)
    filter_upwards with x
    simp [h, F]
  have ht := hc.tendsto 0
  rw [h0, tendsto_iff_edist_tendsto_0] at ht
  refine ht.congr fun z => ?_
  rw [Lp.toLp_compMeasurePreserving hg (hm z), Lp.edist_toLp_toLp]
  rfl

end Input2FullVolumeL2TranslationContinuity063
