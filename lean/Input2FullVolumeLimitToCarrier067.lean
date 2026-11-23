import Definitions608R277
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology ContDiff Pointwise ComplexInnerProductSpace ENNReal
namespace Input2FullVolumeLimitToCarrier067
open KWSeamm280 KWSzaHtail258

theorem full_volume_limit_to_carrier
    (g : ℕ → X3 → CValue) (h : X3 → CValue)
    (hg : ∀ n, MemLp (g n) 2 (volume : Measure X3))
    (hh : MemLp h 2 (volume : Measure X3))
    (hlim : Tendsto (fun n => eLpNorm (fun x => g n x - h x) 2
      (volume : Measure X3)) atTop (𝓝 (0 : ℝ≥0∞))) :
    ∃ hgX : ∀ n, MemLp (g n) 2 muX,
      ∃ hhX : MemLp h 2 muX,
        Tendsto (fun n => (hgX n).toLp (g n)) atTop
          (𝓝 (hhX.toLp h)) := by
  have hle : muX ≤ (volume : Measure X3) := by
    unfold muX
    exact Measure.restrict_le_self
  refine ⟨fun n => (hg n).mono_measure hle, hh.mono_measure hle, ?_⟩
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => zero_le _) (fun n => ?_)
  rw [Lp.edist_toLp_toLp]
  exact eLpNorm_mono_measure _ hle

end Input2FullVolumeLimitToCarrier067
