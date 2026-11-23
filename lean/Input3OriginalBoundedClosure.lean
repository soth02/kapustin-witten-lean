import Input3BoundedSlabLimit
import Input3SlotLimitOriginal

open Set Filter KWTargetPerturbation KWXprimeU1
open KWFprime255 (Fprime)
open Input3OriginalProjectors (Q)
open Input3ModeCommutation (Fchart)
open MWLitXprimeUniformSlotLimit755 (slots)
open MWLitLprimeCLM775 (Lprime)
open MWLitL8CshellLeanTwin1192 (L8PropShell1192)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3FiniteForcing

theorem bounded_closure : BoundedLimitClosure := by
  intro q f M hN hF
  obtain ⟨σ,hσ,U,hc,hp,htr,hl⟩ := slab_limit q M hN
  obtain ⟨v,he,hv⟩ := member_from_limit (fun n => q (σ n)) M (fun n => hN (σ n)) U hc hp htr hl
  refine ⟨v,equation_from_limit (fun n => q (σ n)) v f ?_ ?_,hv⟩
  · intro j p hps
    rw [← fieldSlots_chart v he j hps]; exact hl j p hps
  · exact fun p hps => (hF p hps).comp hσ.tendsto_atTop

theorem inverse_of_approximation (hA : BoundedFiniteApproximation) (C : ℝ) (hL8 : L8PropShell1192 C) :
    ∃ R : Fprime →L[ℝ] Xprime, (∀ f, ‖R f‖ ≤ 16*C*‖f‖) ∧
      R.comp Lprime = ContinuousLinearMap.id ℝ Xprime ∧
      Lprime.comp R = ContinuousLinearMap.id ℝ Fprime :=
  full_inverse hA bounded_closure C hL8

end Input3FiniteForcing
