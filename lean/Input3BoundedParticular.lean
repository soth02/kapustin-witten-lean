import Input3SmallHeightParticular
import Input3FiniteIntervalParticular
import Input3ForcingBoundaryValue

open Set Filter
open MWLitSpModeContract784 (ModeState ModeProfileRhoBound ModeAdmissible Hmode Amode M3Tmode)
open Input3OriginalProjectors (band Label)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3ModeSurjectivity

theorem bounded_particular (n : Label) (g : ℝ → ModeState) (hga : ModeAdmissible n g) {C : ℝ}
    (hg : ModeProfileRhoBound C (fun s => s • g s)) :
    ∃ (w : ℝ → ModeState) (B : ℝ), (∀ s ∈ band, ‖w s‖ ≤ B) ∧
      ContinuousWithinAt w (Ioc (0:ℝ) 4) 4 ∧
      ∀ s ∈ band, HasDerivAt w ((s⁻¹ • Amode + Hmode n) (w s) + M3Tmode (g s)) s := by
  obtain ⟨b,v,Bv,hb,hb4,hvB,hv⟩ := small_height n g hga hg
  let a := b/2
  have ha : 0<a := half_pos hb
  have hab : a<b := half_lt_self hb
  have ha4 := hab.trans hb4
  obtain ⟨G,hG,hGe⟩ := extend_weight hg
  have hC : ContinuousOn (fun s => M3Tmode (G s)) (Icc a 4) :=
    M3Tmode.continuous.comp_continuousOn (hG.mono (fun _ h => ⟨ha.trans_le h.1,h.2⟩))
  obtain ⟨f,hfa,hf⟩ := finite_ivp n ha ha4 _ hC (v a)
  let w := fun s : ℝ => if s<a then v s else f s
  have wa : w a = v a := by simp [w,hfa]
  have hv' (s : ℝ) (hs : s≤a) : w s = v s := by
    rcases hs.lt_or_eq with h|rfl
    · exact if_pos h
    · exact wa
  have hf' (s : ℝ) (hs : a≤s) : w s = f s := if_neg (not_lt.mpr hs)
  have hfc : ContinuousOn f (Icc a 4) := fun s hs => (hf s hs).continuousWithinAt
  obtain ⟨Bf,hfB⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  refine ⟨w,max Bv Bf,fun s hs => ?_,?_,fun s hs => ?_⟩
  · by_cases e : s<a
    · rw [hv' s e.le]; exact (hvB s ⟨hs.1,e.trans hab⟩).trans (le_max_left _ _)
    · have ea := le_of_not_gt e
      rw [hf' s ea]; exact (hfB s ⟨ea,hs.2.le⟩).trans (le_max_right _ _)
  · have h := (hfc 4 ⟨ha4.le,le_rfl⟩).congr (fun z hz => hf' z hz.1) (hf' 4 ha4.le)
    exact h.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Ioi a,isOpen_Ioi,ha4,fun _ h => ⟨h.1.le,h.2.2⟩⟩)
  · rcases lt_trichotomy s a with h|rfl|h
    · rw [hv' s h.le]
      exact (hv s ⟨hs.1,h.trans hab⟩).congr_of_eventuallyEq
        (by filter_upwards [Iio_mem_nhds h] with t ht using hv' t (le_of_lt ht))
    · let L := fun y : ℝ => y⁻¹ • Amode + Hmode n
      let d := L a (v a) + M3Tmode (g a)
      have hdL : HasDerivWithinAt w d (Iic a) a :=
        (hv a ⟨ha,hab⟩).hasDerivWithinAt.congr_of_mem hv' (show a∈Iic a from mem_Iic.mpr le_rfl)
      have hfA := hf a ⟨le_rfl,ha4.le⟩
      rw [hfa,hGe hs] at hfA
      have hdR : HasDerivWithinAt w d (Icc a 4) a :=
        hfA.congr_of_mem (fun z hz => hf' z hz.1) ⟨le_rfl,ha4.le⟩
      rw [wa]
      apply (hdL.union hdR).hasDerivAt
      apply mem_of_superset (Iio_mem_nhds ha4)
      intro z hz
      exact (le_total z a).elim Or.inl (fun h => Or.inr ⟨h,hz.le⟩)
    · have he := (hf s ⟨h.le,hs.2.le⟩).hasDerivAt (Icc_mem_nhds h hs.2)
      rw [hGe hs,← hf' s h.le] at he
      exact he.congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds h] with z hz using hf' z (le_of_lt hz))

end Input3ModeSurjectivity
