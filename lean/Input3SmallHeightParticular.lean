import Input3ForcedHalfLine
import Input3ModeRangeTransfer

open Set Filter
open MWLitSpModeContract784 (ModeState ModeAdmissible ModeProfileRhoBound Amode Hmode M3Tmode extendIci)
open Input3OriginalProjectors (band Label)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3ModeSurjectivity

theorem small_height (n : Label) (g : ℝ → ModeState) (hga : ModeAdmissible n g) {C : ℝ}
    (hg : ModeProfileRhoBound C (fun s => s • g s)) :
    ∃ (a : ℝ) (w : ℝ → ModeState) (B : ℝ), 0<a ∧ a<4 ∧
      (∀ y ∈ Ioo 0 a, ‖w y‖ ≤ B) ∧
      ∀ y ∈ Ioo 0 a, HasDerivAt w ((y⁻¹ • Amode + Hmode n) (w y) + M3Tmode (g y)) y := by
  let D := 100*(1+‖Hmode n‖)
  have hD : 1<D := by dsimp [D]; linarith [norm_nonneg (Hmode n)]
  let T := Real.log D
  have hT : -Real.log 4 < T := by
    have := Real.log_pos hD
    have h4 := Real.log_pos (by norm_num : (1:ℝ)<4)
    dsimp only [T]; linarith
  have hE : Real.exp (-T) = D⁻¹ := by rw [Real.exp_neg,Real.exp_log (by linarith : 0<D)]
  have hsmall : 10*Real.exp (-T)*‖Hmode n‖ < 1/2 := by
    rw [hE]
    have hd : 0<D := by linarith
    rw [show 10*D⁻¹*‖Hmode n‖ = (10*‖Hmode n‖)/D by ring,div_lt_iff₀ hd]
    dsimp [D]
    linarith [norm_nonneg (Hmode n)]
  have h4 : Real.exp (-T) < 4 := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<4),Real.exp_lt_exp]
    linarith
  let R := fun t : ℝ => Real.exp (-t)
  let G := fun t : ℝ => M3Tmode (R t • g (R t))
  have hR (t : ℝ) (ht : t ∈ Ici T) : R t ∈ band :=
    ⟨Real.exp_pos _,lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg ht)) h4⟩
  have hc : ContinuousOn G (Ici T) :=
    M3Tmode.continuous.comp_continuousOn ((profile_cont hg).comp
      (Real.continuous_exp.comp continuous_neg).continuousOn hR)
  have hb (t : ℝ) (ht : t ∈ Ici T) : ‖G t‖ ≤ ‖M3Tmode‖*C :=
    (M3Tmode.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hg.1 _ (hR t ht)) (norm_nonneg _))
  have ha : ModeAdmissible n G := by
    intro hn t
    change (Matrix.toLin' _) ((R t) • g (R t) 1) = _
    rw [hga hn,smul_zero,map_zero]
  obtain ⟨U,hU⟩ := MWLitSpModeHalfLineExistence849.halfLine_exists n T hT hsmall G ha hc
    ⟨_,hb⟩ 0 (Submodule.zero_mem _)
  let w := fun y : ℝ => extendIci T U (-Real.log y)
  refine ⟨Real.exp (-T),w,‖U‖,Real.exp_pos _,h4,fun y _ => MWLitSpModeHalfLineExistence849.norm_extendIci_le T U _,?_⟩
  intro y hy
  have hlt : T < -Real.log y := by linarith [(Real.log_lt_iff_lt_exp hy.1).mpr hy.2]
  have d := forced_halfLine_hasDerivAt n T G hc hb U 0 hU (-Real.log y) hlt
  have e := d.scomp y (Real.hasDerivAt_log hy.1.ne').neg
  apply e.congr_deriv
  have hR' : R (-Real.log y) = y := by simp [R,Real.exp_log hy.1]
  simp only [neg_neg,Real.exp_log hy.1,G,hR',map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,w,neg_smul,smul_sub,smul_add,smul_neg,inv_smul_smul₀ hy.1.ne']
  abel

end Input3ModeSurjectivity
