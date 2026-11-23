import Input3OriginalPiF
import Input3PhysicalSlabCommutation
import MWLitFprimeCommutation891
import MWLitLprimeCLM775

open KWTargetPerturbation KWXprimeU1 MeasureTheory Set
open Input3OriginalProjectors
open KWFmu370 (St)
open MWLitSpModeContract784 (PiCommChart PiFChart modeProjFun)
open MWLitLprimePhysicalLinearMap772
open Input3FiniteDimg (ProjectionChart)
open Input3ImageData (chart)
set_option autoImplicit false
noncomputable section
namespace Input3ModeCommutation

theorem physical_chart (P : Label → Xprime →ₗ[ℝ] Xprime) (hP : ProjectionChart P) : PiCommChart P := by
  intro n u p hp
  obtain ⟨U,hc,hper,hU,⟨C,_,_,hD⟩,_⟩ := u.property
  obtain ⟨t,ht⟩ := select_samples n
  have hv : EqOn (candidate n t U) (chart (P n u)) Q := by
    intro q hq
    exact ((sample_value ht U hc.continuousOn q hq.2).trans (represented_moment n hU q hq.2).symm).trans
      (hP n u hq).symm
  exact ((lphysSlab_eqOn_Q0box hv hp).symm.trans (physical_slab ht U hc hper (hD 3) p hp.2)).trans
    (represented_moment n (lphysSlab_eqOn_Q0box hU) p hp.2).symm

theorem commutes (P : Label → Xprime →ₗ[ℝ] Xprime) (hP : ProjectionChart P)
    (F : Label → KWFprime255.Fprime →ₗ[ℝ] KWFprime255.Fprime) (hF : PiFChart F) :
    ∀ n u, MWLitLprimeCLM775.LprimeLin (P n u) = F n (MWLitLprimeCLM775.LprimeLin u) :=
  MWLitFprimeCommutation891.pi_comm_fprime _ MWLitLprimeCLM775.LprimeLin_val P F hF (physical_chart P hP)

theorem exists_commuting_projectors :
    ∃ (P : Label → Xprime →ₗ[ℝ] Xprime) (F : Label → KWFprime255.Fprime →ₗ[ℝ] KWFprime255.Fprime),
      ProjectionChart P ∧ PiFChart F ∧ PiCommChart P ∧
      ∀ n u, MWLitLprimeCLM775.LprimeLin (P n u) = F n (MWLitLprimeCLM775.LprimeLin u) := by
  obtain ⟨P,hP⟩ := exists_projectors
  obtain ⟨F,hF⟩ := exists_forcing_projectors
  exact ⟨P,F,hP,hF,physical_chart P hP,commutes P hP F hF⟩

end Input3ModeCommutation
