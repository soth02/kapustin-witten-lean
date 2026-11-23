import Input3BoundedParticular
import Input3BoundedODERegularity

open Set
open MWLitSpModeContract784 (ModeState ModeProfileRhoBound ModeAdmissible Hmode Amode M3Tmode slotMat slotLin)
open Input3OriginalProjectors (Label band)
set_option autoImplicit false
noncomputable section
namespace Input3ModeSurjectivity

theorem admissible_particular (n : Label) (g : ℝ → ModeState) (hga : ModeAdmissible n g) {C : ℝ}
    (hg : ModeProfileRhoBound C (fun s => s • g s)) :
    ∃ (w : ℝ → ModeState) (B : ℝ), ModeAdmissible n w ∧ (∀ s ∈ band, ‖w s‖ ≤ B) ∧
      ContinuousWithinAt w (Ioc (0:ℝ) 4) 4 ∧
      ∀ s ∈ band, HasDerivAt w ((s⁻¹ • Amode + Hmode n) (w s) + M3Tmode (g s)) s := by
  obtain ⟨v,B,hB,h4,hd⟩ := bounded_particular n g hga hg
  by_cases hn : n=0
  · subst n
    let P : ModeState →L[ℝ] ModeState := LinearMap.toContinuousLinearMap
      (LinearMap.pi ![LinearMap.proj (0 : Fin 2),0] : ModeState →ₗ[ℝ] ModeState)
    have hA (x : ModeState) : P (Amode x) = Amode (P x) := by
      funext i
      fin_cases i <;> simp [P,Amode,slotMat,slotLin]
    have hM (s : ℝ) : P (M3Tmode (g s)) = M3Tmode (g s) := by
      funext i
      fin_cases i <;> simp [P,M3Tmode,slotMat,slotLin,hga rfl]
    refine ⟨fun s => P (v s),‖P‖*B,fun _ s => by simp [P],
      fun s hs => (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB s hs) (norm_nonneg _)),
      P.continuous.continuousAt.comp_continuousWithinAt h4,fun s hs => ?_⟩
    have he := P.hasFDerivAt.comp_hasDerivAt s (hd s hs)
    simpa only [MWLitHalfLineOriginalGerm883.hmode_zero,add_zero,ContinuousLinearMap.smul_apply,map_add,map_smul,hA,hM]
      using he
  · exact ⟨v,B,fun h => (hn h).elim,hB,h4,hd⟩

end Input3ModeSurjectivity
