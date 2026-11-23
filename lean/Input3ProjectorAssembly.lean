import Input3FiniteDimg920
import MWLitFiniteRangeApplication914
import MWLitInputChartDetermination891
import Consumer368

open KWTargetPerturbation KWXprimeU1 Set MeasureTheory
open MWLitSpModeContract784 Input3ImageData Input3FiniteDimg
set_option autoImplicit false
noncomputable section
namespace Input3OriginalProjectors

abbrev Q := KWMW268.Q0box 0
abbrev Label := Fin 3 → ℤ

theorem projected_add (n : Label) (u v : Xprime) {p : Point} (hp : p ∈ Q) :
    modeProjFun n (chart (u+v)) p = modeProjFun n (chart u) p + modeProjFun n (chart v) p := by
  have hx (a : Point) : chart (u+v) a = chart u a + chart v a := by
    rw [chart,Xprime_add_val,map_add]
    rfl
  simp only [modeProjFun,hx,smul_add]
  rw [integral_add (MWLitFiniteRangeApplication914.kernel_slice_integrable n u hp)
    (MWLitFiniteRangeApplication914.kernel_slice_integrable n v hp),smul_add]

theorem projected_smul (n : Label) (c : ℝ) (u : Xprime) (p : Point) :
    modeProjFun n (chart (c•u)) p = c • modeProjFun n (chart u) p := by
  have hx (a : Point) : chart (c•u) a = c • chart u a := by
    rw [chart,Xprime_smul_val,map_smul]
    rfl
  simp only [modeProjFun,hx]
  simp_rw [smul_comm (modeKernel n _) c,integral_smul,smul_comm (1/216:ℝ) c]

theorem assemble (hmem : ∀ (n : Label) (u : Xprime), ∃ v : KWHmu396.HmuSub 0 0,
    EqOn (KWMW268.T268 0 v) (modeProjFun n (chart u)) Q ∧ XPred (KWHmu396.mkH 0 0 v)) :
    ∃ PiX : Label → Xprime →ₗ[ℝ] Xprime, ProjectionChart PiX := by
  have h (n : Label) (u : Xprime) : ∃ v : Xprime, EqOn (chart v) (modeProjFun n (chart u)) Q := by
    obtain ⟨v,hv,hX⟩ := hmem n u
    exact ⟨⟨KWHmu396.mkH 0 0 v,hX⟩,hv⟩
  choose f hf using h
  let M (n : Label) : Xprime →ₗ[ℝ] Xprime :=
    {toFun := f n
     map_add' := fun u v => by
       apply MWLitInputChartDetermination891.xprime_eq_of_chart
       intro p hp
       change chart (f n (u+v)) p = chart (f n u + f n v) p
       rw [hf n _ hp,projected_add n u v hp,← hf n u hp,← hf n v hp]
       simp only [chart,Xprime_add_val,map_add,Pi.add_apply]
     map_smul' := fun c u => by
       apply MWLitInputChartDetermination891.xprime_eq_of_chart
       intro p hp
       change chart (f n (c•u)) p = chart (c • f n u) p
       rw [hf n _ hp,projected_smul,← hf n u hp]
       simp only [chart,Xprime_smul_val,map_smul,Pi.smul_apply] }
  exact ⟨M,hf⟩

end Input3OriginalProjectors
