import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Group.Measure

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Input2SteklovTranslation525

-- The compact-open topology makes real translations a continuous family.
private noncomputable def shift (h : ℝ) : C(ℝ, ℝ) :=
  ⟨fun R => R + h, continuous_id.add continuous_const⟩
private theorem shift_continuous : Continuous (shift : ℝ → C(ℝ, ℝ)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_snd.add continuous_fst
private theorem shift_preserving (h : ℝ) : MeasurePreserving (shift h) volume volume :=
  measurePreserving_add_right volume h

-- Pure interval geometry, including equality h=h0, needs no regularity of g.
theorem indicator_agreement {K : Type} [Zero K] (a c h0 h R : ℝ)
    (hh : 0 ≤ h) (hh0 : h ≤ h0) (hR : R ∈ Ioo a c) (g : ℝ → K) :
    (Ioo a (c+h0)).indicator g (R+h) = g (R+h) ∧
    (Ioo a (c+h0)).indicator g R = g R := by
  constructor
  · apply indicator_of_mem
    constructor <;> linarith [hR.1, hR.2]
  · apply indicator_of_mem
    constructor <;> linarith [hR.1, hR.2]

theorem translation_tendsto {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (a c h0 : ℝ) (hac : a < c) (hh0 : 0 < h0)
    (g : ℝ → K) (hg : MemLp g 2 (volume.restrict (Set.Ioo a (c + h0)))) :
    Tendsto (fun h : ℝ => eLpNorm (fun R : ℝ => g (R + h) - g R) 2
      (volume.restrict (Set.Ioo a c))) (𝓝[>] 0) (𝓝 0) := by
  let f : ℝ → K := (Ioo a (c+h0)).indicator g
  have hf : MemLp f 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict measurableSet_Ioo).2 hg
  have H := ((continuous_const.compMeasurePreservingLp shift_continuous
    shift_preserving (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) :
      Continuous (fun h : ℝ => Lp.compMeasurePreserving (shift h)
        (shift_preserving h) (hf.toLp f))).tendsto 0).edist
    (tendsto_const_nhds (x := hf.toLp f))
  have hz : Lp.compMeasurePreserving (shift 0) (shift_preserving 0) (hf.toLp f) =
      hf.toLp f := by
    change (hf.comp_measurePreserving (shift_preserving 0)).toLp (f ∘ shift 0) = _
    apply MemLp.toLp_congr
    filter_upwards [] with R
    simp [shift]
  rw [hz, edist_self] at H
  have HG : Tendsto (fun h : ℝ => eLpNorm (fun R => f (R+h) - f R) 2 volume)
      (𝓝 0) (𝓝 0) := by
    convert H using 1
    funext h
    change _ = edist ((hf.comp_measurePreserving (shift_preserving h)).toLp
      (f ∘ shift h)) (hf.toLp f)
    rw [Lp.edist_toLp_toLp]
    rfl
  have HB : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ h ∧ h ≤ h0 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hh0).filter_mono
      nhdsWithin_le_nhds] with h hpos hsmall
    exact ⟨le_of_lt hpos, le_of_lt hsmall⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (HG.mono_left nhdsWithin_le_nhds) (Eventually.of_forall (fun _ => bot_le))
  filter_upwards [HB] with h hh
  calc
    eLpNorm (fun R => g (R+h) - g R) 2 (volume.restrict (Ioo a c)) =
        eLpNorm (fun R => f (R+h) - f R) 2 (volume.restrict (Ioo a c)) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with R hR
      obtain ⟨h1,h2⟩ := indicator_agreement a c h0 h R hh.1 hh.2 hR g
      dsimp [f]
      rw [h1,h2]
    _ ≤ _ := eLpNorm_mono_measure _ Measure.restrict_le_self

end Input2SteklovTranslation525