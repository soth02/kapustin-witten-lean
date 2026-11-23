import Input3OriginalModeBijection
import MWLitL8CshellLeanTwin1192

open KWTargetPerturbation KWXprimeU1 Set
open Input3OriginalProjectors (Label Q)
open Input3ModeCommutation
open MWLitSpModeContract784 (modeProjFun PiFChart LprimeMode)
open Input3FiniteDimg (ProjectionChart)
open MWLitFiniteRangeApplication914 (IsFinX)
open MWLitL8CshellLeanTwin1192 (L8PropShell1192)
open KWFprime255 (Fprime)
open MWLitLprimeCLM775 (LprimeLin Lprime)
set_option autoImplicit false
noncomputable section
namespace Input3FiniteForcing

def IsFinF (f : Fprime) : Prop := ∃ S : Finset Label,
  EqOn (Fchart f) (fun p => ∑ n ∈ S, modeProjFun n (Fchart f) p) Q

noncomputable def forcingChart : Fprime →ₗ[ℝ] (Point → KWFmu370.St) :=
  (KWFmu387.TVq 0 KWFmu370.St (1/3) 0).comp
    ((KWGraph545.FperSub540 0 0).subtype.comp KWFprime255.FPredSub.subtype)

theorem reconstruct (F : Label → Fprime →ₗ[ℝ] Fprime) (hF : PiFChart F) (f : Fprime)
    (S : Finset Label) (hS : EqOn (Fchart f) (fun p => ∑ n ∈ S,modeProjFun n (Fchart f) p) Q) :
    f = ∑ n ∈ S, F n f := by
  apply output_ext
  intro p hp
  change Fchart f p = forcingChart (∑ n ∈ S, F n f) p
  rw [map_sum,Finset.sum_apply]
  exact (hS hp).trans (Finset.sum_congr rfl (fun n _ => (hF n f p hp).symm))

theorem finite_sum_solve (P : Label → Xprime →ₗ[ℝ] Xprime) (hP : ProjectionChart P)
    (F : Label → Fprime →ₗ[ℝ] Fprime) (hF : PiFChart F) (S : Finset Label) (g : Label → Fprime) :
    ∃ u : Xprime, IsFinX u ∧ Lprime u = ∑ n ∈ S, F n (g n) := by
  have hs (n : Label) : ∃ z : Xprime, LprimeLin (P n z) = F n (g n) := by
    obtain ⟨v,he⟩ := (Input3ModeSurjectivity.bijective P hP F hF n).surjective
      ⟨F n (g n),LinearMap.mem_range_self _ _⟩
    obtain ⟨z,hz⟩ := v.property
    exact ⟨z,hz ▸ congrArg Subtype.val he⟩
  choose z hz using hs
  refine ⟨∑ n ∈ S,P n (z n),MWLitFiniteRangeApplication914.isFinX_of_ranges P hP S z,?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl (fun n _ => hz n)

theorem finite_solve (f : Fprime) (hf : IsFinF f) : ∃ u : Xprime, IsFinX u ∧ Lprime u = f := by
  obtain ⟨P,F,hP,hF,_,_⟩ := exists_commuting_projectors
  obtain ⟨S,hS⟩ := hf
  obtain ⟨u,hu,he⟩ := finite_sum_solve P hP F hF S (fun _ => f)
  exact ⟨u,hu,he.trans (reconstruct F hF f S hS).symm⟩

theorem finite_solve_bound (C : ℝ) (hL8 : L8PropShell1192 C) (f : Fprime) (hf : IsFinF f) :
    ∃! u : Xprime, Lprime u = f ∧ IsFinX u ∧ ‖u‖ ≤ C*‖f‖ := by
  obtain ⟨u,hu,hf⟩ := finite_solve f hf
  exact ⟨u,⟨hf,hu,(hL8.2 u hu).trans_eq (by rw [hf])⟩,
    fun z hz => Input3PhysicalInjective.injective (hz.1.trans hf.symm)⟩

end Input3FiniteForcing
