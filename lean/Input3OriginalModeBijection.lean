import Input3AdmissibleParticular
import Input3UpperTraceBijection

open KWTargetPerturbation KWXprimeU1 Set
open Input3OriginalProjectors (band Label Q)
open Input3ModeCommutation
open MWLitSpModeContract784 (ModeState ModeAdmissible PiPlusMode EPlusSpace GermSpace boundaryEval
  Amode Hmode M3Tmode LprimeMode PiFChart PiCommChart)
open Input3FiniteDimg (ProjectionChart)
open KWFprime255 (Fprime)
open MWLitLprimeCLM775 (LprimeLin)
set_option autoImplicit false
noncomputable section
namespace Input3ModeSurjectivity

theorem mode_solvable (n : Label) : Solvable n := by
  intro g hga hg
  obtain ⟨C,hC,hg⟩ := hg
  obtain ⟨w,B,hwa,hB,h4,hd⟩ := admissible_particular n g hga hg
  let b : EPlusSpace n := ⟨PiPlusMode n (w 4),LinearMap.mem_range_self _ _⟩
  obtain ⟨v,hv⟩ := (boundary_bijective n).surjective b
  have hface : PiPlusMode n (v.val 4) = PiPlusMode n (w 4) := congrArg Subtype.val hv
  obtain ⟨hva,_,hv4,hvd,⟨D,hD⟩⟩ := (MWLitModeSolutionSubmodule856.mem_germSpace_iff n v.val).mp v.property
  let W := fun s => w s - v.val s
  have hW (s : ℝ) (hs : s ∈ band) : ‖W s‖ ≤ B+D := (norm_sub_le _ _).trans (add_le_add (hB s hs) (hD s hs))
  have hWD (s : ℝ) (hs : s ∈ band) : HasDerivAt W ((s⁻¹ • Amode + Hmode n) (W s) + M3Tmode (g s)) s := by
    have hh := (hd s hs).sub (hvd s hs)
    apply hh.congr_deriv
    rw [show W s = w s-v.val s from rfl,map_sub]
    abel
  refine ⟨W,fun hn s => ?_,hWD,h4.sub hv4,?_,regular_ode n g W hC
    ((norm_nonneg _).trans (hW 1 (by constructor <;> norm_num))) hg hW hWD⟩
  · change w s 1 - v.val s 1 = 0
    rw [hwa hn s,hva hn s,sub_zero]
  · change PiPlusMode n (w 4-v.val 4) = 0
    rw [map_sub,hface,sub_self]

theorem bijective (P : Label → Xprime →ₗ[ℝ] Xprime) (hP : ProjectionChart P)
    (F : Label → Fprime →ₗ[ℝ] Fprime) (hF : PiFChart F) (n : Label) :
    Function.Bijective (LprimeMode LprimeLin P F (commutes P hP F hF) n) := by
  refine ⟨fun x y h => Subtype.ext (Input3PhysicalInjective.injective
    (show MWLitLprimeCLM775.Lprime x.val = MWLitLprimeCLM775.Lprime y.val from congrArg Subtype.val h)),?_⟩
  exact surjective_of_solvable P hP F hF n (mode_solvable n)

theorem joint_physical_mode_tuple :
    ∃ (Lprime : Xprime →ₗ[ℝ] Fprime),
      (∀ x, (Lprime x).val = MWLitLprimePhysicalLinearMap772.LphysPer x) ∧
      ∃ (P : Label → Xprime →ₗ[ℝ] Xprime) (F : Label → Fprime →ₗ[ℝ] Fprime),
        ProjectionChart P ∧ PiFChart F ∧ PiCommChart P ∧
        ∃ hcomm : ∀ n u, Lprime (P n u) = F n (Lprime u),
          ∀ n, Function.Bijective (LprimeMode Lprime P F hcomm n) := by
  obtain ⟨P,F,hP,hF,hchart,hcomm⟩ := exists_commuting_projectors
  exact ⟨LprimeLin,MWLitLprimeCLM775.LprimeLin_val,P,F,hP,hF,hchart,hcomm,bijective P hP F hF⟩

end Input3ModeSurjectivity
