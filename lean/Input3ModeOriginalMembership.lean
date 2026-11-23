import Input3ModeProfileRegularity

open KWTargetPerturbation KWXprimeU1 Set Filter
open Input3OriginalProjectors
open KWFmu370 (St)
open MWLitSpModeContract784 (ModeState ModeProfileRhoBound ModeAdmissible PiPlusMode embedModeProfile)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3ModeSurjectivity

theorem projecting_rows (n : Label) (v : ModeState) (h0 : n=0 → v 1=0)
    (h : PiPlusMode n v = 0) (i : Fin 2) : KWXprimeU0.PiPlus (row i v) = 0 := by
  apply KWXprimeU0.flat.injective
  simp only [map_zero]
  change KWXprimeU0.flat (KWXprimeU0.flat.symm ((KWXprimeU0.PiCoord.map (Rat.cast : ℚ → ℝ)).mulVec
    (KWXprimeU0.flat (KWXprimeU0.flat.symm (v i))))) = 0
  simp only [LinearEquiv.apply_symm_apply]
  fin_cases i
  · exact congrFun h 0
  · by_cases hn : n=0
    · change (KWXprimeU0.PiCoord.map (Rat.cast : ℚ → ℝ)).mulVec (v 1) = 0
      rw [h0 hn,Matrix.mulVec_zero]
    · have e := congrFun h 1
      simpa [PiPlusMode,hn,MWLitSpModeContract784.cast24] using e

theorem xprime_of_mode_profile (n : Label) (w : ℝ → ModeState) (hwa : ModeAdmissible n w)
    (hd : ∀ s ∈ band, DifferentiableAt ℝ w s) (h4 : ContinuousWithinAt w (Ioc (0:ℝ) 4) 4)
    (htr : PiPlusMode n (w 4)=0) (hb : ∃ C : ℝ, 0≤C ∧ ModeProfileRhoBound C w ∧
      ModeProfileRhoBound C (fun s => s • deriv w s)) :
    ∃ u : Xprime, EqOn (Input3ImageData.chart u) (embedModeProfile n w) Q := by
  obtain ⟨C,hC,hw,hdw⟩ := hb
  let f := fun i : Fin 2 => fun s : ℝ => row i (w s)
  let d := fun i : Fin 2 => fun s : ℝ => row i (s • deriv w s)
  have hc (i : Fin 2) : ContDiffOn ℝ 1 (f i) band := (row i).contDiff.comp_contDiffOn (profile_smooth hd hdw)
  have hder (i : Fin 2) (s : ℝ) (hs : s ∈ band) : HasDerivAt (f i) (s⁻¹ • d i s) s := by
    have he := (row i).hasFDerivAt.comp_hasDerivAt s (hd s hs).hasDerivAt
    simpa only [f,d,map_smul,inv_smul_smul₀ hs.1.ne'] using he
  have hT (i : Fin 2) : Tendsto (fun s => KWXprimeU0.PiPlus (f i s)) (𝓝[<] 4) (𝓝 0) := by
    have ht : Tendsto w (𝓝[<] 4) (𝓝 (w 4)) :=
      h4.mono_left (nhdsWithin_mono _ (Ioo_subset_Ioc_self : Ioo (0:ℝ) 4 ⊆ Ioc 0 4) |>
        (fun h => (nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0:ℝ)<4)) ▸ h))
    have ht1 := ((KWXprimeU0.PiPlus.toContinuousLinearMap.comp (row i)).continuous.tendsto (w 4)).comp ht
    rw [show KWXprimeU0.PiPlus.toContinuousLinearMap.comp (row i) (w 4) = 0 from projecting_rows n (w 4)
      (fun hn => hwa hn 4) htr i] at ht1
    exact ht1
  obtain ⟨v,hv,hX⟩ := KWX4Consumer368.candidate_for_X5 (lift n (f 0) (f 1)) (lift_smooth n (hc 0) (hc 1))
    (lift_periodic n _ _) (lift_trace n (hT 0) (hT 1))
    (reduced_bound n hC (row_bound 0 hw) (row_bound 1 hw) (row_bound 0 hdw) (row_bound 1 hdw) (hder 0) (hder 1))
  exact ⟨⟨KWHmu396.mkH 0 0 v,hX⟩,by rw [embed_lift]; exact hv⟩

end Input3ModeSurjectivity
