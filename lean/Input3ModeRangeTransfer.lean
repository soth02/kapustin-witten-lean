import Input3ModeForcingProfile
import Input3ModeOriginalMembership

open KWTargetPerturbation KWXprimeU1 Set
open Input3OriginalProjectors Input3ModeCommutation
open KWFprime255 (Fprime)
open MWLitSpModeContract784 (ModeState ModeProfileRhoBound ModeAdmissible embedModeProfile PiFChart
  PiPlusMode LprimeMode Amode Hmode M3Tmode)
open MWLitLprimeCLM775 (LprimeLin)
open Input3FiniteDimg (ProjectionChart)
set_option autoImplicit false
noncomputable section
namespace Input3ModeSurjectivity

def Solves (n : Label) (g w : ℝ → ModeState) : Prop :=
  ModeAdmissible n w ∧
    (∀ s ∈ band, HasDerivAt w ((s⁻¹ • Amode + Hmode n) (w s) + M3Tmode (g s)) s) ∧
    ContinuousWithinAt w (Ioc (0:ℝ) 4) 4 ∧ PiPlusMode n (w 4)=0 ∧
    ∃ C : ℝ, 0≤C ∧ ModeProfileRhoBound C w ∧ ModeProfileRhoBound C (fun s => s • deriv w s)

def Solvable (n : Label) : Prop := ∀ g : ℝ → ModeState, ModeAdmissible n g →
  (∃ C : ℝ, 0≤C ∧ ModeProfileRhoBound C (fun s => s • g s)) → ∃ w : ℝ → ModeState, Solves n g w

theorem surjective_of_solvable (P : Label → Xprime →ₗ[ℝ] Xprime) (hP : ProjectionChart P)
    (F : Label → Fprime →ₗ[ℝ] Fprime) (hF : PiFChart F) (n : Label) (H : Solvable n) :
    Function.Surjective (LprimeMode LprimeLin P F (commutes P hP F hF) n) := by
  rintro ⟨f,hf⟩
  obtain ⟨f',rfl⟩ := hf
  obtain ⟨g,hga,hg,hgF⟩ := forcing_profile F hF n f'
  obtain ⟨w,hwa,hode,h4,htr,hb⟩ := H g hga hg
  have hd := fun s (hs : s ∈ band) => (hode s hs).differentiableAt
  obtain ⟨u,hu⟩ := xprime_of_mode_profile n w hwa hd h4 htr hb
  have he := (MWLitSpModeOdeIffLphysSlabLean805.mode_ode_iff_lphys_slab n w g hwa hga hd).mp
    (fun s hs => (hode s hs).deriv)
  have hval : LprimeLin u = F n f' := by
    apply output_ext
    intro p hp
    exact ((MWLitLprimePhysicalLinearMap772.lphysSlab_eqOn_Q0box hu.symm hp).symm.trans (he p hp)).trans
      ((MWLitLprimePhysicalLinearMap772.Jop_apply _).trans (hgF hp).symm)
  refine ⟨⟨P n u,LinearMap.mem_range_self _ u⟩,Subtype.ext ?_⟩
  change LprimeLin (P n u) = F n f'
  rw [commutes P hP F hF,hval,output_fixed F hF]

end Input3ModeSurjectivity
