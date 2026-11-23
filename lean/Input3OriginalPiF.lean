import Input3GeneralMoments
import Input3ForcingField

open KWTargetPerturbation KWXprimeU1 MeasureTheory Set
open Input3FiniteChart (Space)
open Input3OriginalProjectors
open Input3PhysicalKernel (pt pt_height)
open KWFmu370 (St)
open KWFprime255 (Fprime)
open MWLitSpModeContract784 (modeKernel modeProjFun cellPoint PiFChart)
set_option autoImplicit false
noncomputable section
namespace Input3ModeCommutation

abbrev Fchart (f : Fprime) := KWFmu387.TVq 0 St (1/3) 0 f.val.val

theorem output_member (n : Label) (f : Fprime) :
    ∃ v : Fprime, EqOn (Fchart v) (modeProjFun n (Fchart f)) Q := by
  obtain ⟨U,hc,_,he,C,hC,hR⟩ := f.property
  let W := fun p : Point => p 3 • U p
  have hW : ContinuousOn W KWMW272.Slab := (continuous_apply (3:Fin 4)).continuousOn.smul hc
  obtain ⟨t,ht⟩ := all_samples n
  let V := candidate n t U
  have hw (p : Point) : candidate n t W p = p 3 • V p := weighted_candidate n t U p
  have hv (p : Point) (hp : p ∈ KWMW272.Slab) : V p = (p 3)⁻¹ • candidate n t W p := by
    rw [hw,inv_smul_smul₀ hp.1.ne']
  have hsc : ContinuousOn V KWMW272.Slab := by
    apply ContinuousOn.congr _ hv
    exact ((continuous_apply (3:Fin 4)).continuousOn.inv₀ (fun p hp => hp.1.ne')).smul
      (lift_cont n (moment_cont n 0 W hW hR.1) (moment_cont n t W hW hR.1))
  have hB := lift_bound n (show 0≤2*C by positivity) (moment_bound n 0 W hW hC hR)
    (moment_bound n t W hW hC hR)
  let B := MWLitSpModeContract784.modeLiftFactor n*(2*C)
  have hB' : KWFprime255.RhoBound B (fun p => p 3 • V p) := RhoBound_congr (fun p _ => hw p) hB
  have hnB : 0≤B := (norm_nonneg _).trans (hB'.1 (pt 0 1) (Input3FiniteChart.chart_zero (by constructor <;> norm_num)))
  let v := Input3ForcingField.fprimeOfField V hsc (lift_periodic n _ _) ⟨B,hnB,hB'⟩
  refine ⟨v,fun p hp => ?_⟩
  exact (Input3ForcingField.fprimeOfField_chart V hsc (lift_periodic n _ _) ⟨B,hnB,hB'⟩ hp).trans
    ((ht U hc p hp.2).trans (represented_moment n he p hp.2).symm)

theorem output_integrable (n : Label) (f : Fprime) {p : Point} (hp : p ∈ Q) :
    IntegrableOn (fun z => modeKernel n (fun j => p j.castSucc-z j) • Fchart f (cellPoint z (p 3))) cell := by
  obtain ⟨U,hc,_,he,_⟩ := f.property
  apply (slice_int n (fun j => p j.castSucc) U hc hp.2).congr
  filter_upwards [ae_restrict_mem (CubeOrthogonality1160.measurableSet_Q 3)] with z hz
  unfold Fchart
  rw [← he (MWLitOriginalXprimeSliceIntegrability910.cellPoint_mem_Q0box
    ((CubeOrthogonality1160.Q_eq 3) ▸ hz) hp.2),cellPoint_eq]
  rfl

theorem output_ext {f g : Fprime} (h : EqOn (Fchart f) (Fchart g) Q) : f=g :=
  Subtype.ext (Subtype.ext (MWLitLprimePhysicalLinearMap772.FmuQ_eq_of_chart (fun _ hp => h hp)))

theorem exists_forcing_projectors : ∃ PiF : Label → Fprime →ₗ[ℝ] Fprime, PiFChart PiF := by
  choose P hP using output_member
  let L (n : Label) : Fprime →ₗ[ℝ] Fprime :=
    {toFun := P n
     map_add' := fun f g => by
       apply output_ext
       intro p hp
       have h (a : Point) : Fchart (f+g) a = Fchart f a + Fchart g a := by
         simp only [Fchart,KWFprime255.Fprime_add_val,Submodule.coe_add,map_add,Pi.add_apply]
       change Fchart (P n (f+g)) p = Fchart (P n f + P n g) p
       rw [hP n _ hp]
       rw [show Fchart (P n f + P n g) p = Fchart (P n f) p + Fchart (P n g) p by
         simp only [Fchart,KWFprime255.Fprime_add_val,Submodule.coe_add,map_add,Pi.add_apply]]
       rw [hP n _ hp,hP n _ hp]
       simp only [modeProjFun,h,smul_add]
       have h1 := output_integrable n f hp
       have h2 := output_integrable n g hp
       rw [cell,CubeOrthogonality1160.Q_eq] at h1 h2
       rw [integral_add h1 h2,smul_add]
     map_smul' := fun c f => by
       apply output_ext
       intro p hp
       change Fchart (P n (c•f)) p = Fchart (c • P n f) p
       rw [hP n _ hp]
       have h (g : Fprime) (a : Point) : Fchart (c • g) a = c • Fchart g a := by
         simp only [Fchart,KWFprime255.Fprime_smul_val,Submodule.coe_smul,map_smul,Pi.smul_apply]
       rw [h,hP n _ hp]
       simp only [modeProjFun,h]
       simp_rw [smul_comm (modeKernel n _) c,integral_smul,smul_comm (1/216:ℝ) c] }
  exact ⟨L,fun n f _ hp => hP n f hp⟩

end Input3ModeCommutation
