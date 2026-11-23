import Input3OriginalPiF

open KWTargetPerturbation KWXprimeU1 Set MeasureTheory
open Input3OriginalProjectors Input3ModeCommutation
open Input3PhysicalKernel (pt pt_height)
open KWFmu370 (St)
open MWLitSpModeContract784 (ModeState ModeProfileRhoBound ModeAdmissible embedModeProfile PiFChart modeProjFun modeKernel)
set_option autoImplicit false
noncomputable section
namespace Input3ModeSurjectivity

theorem output_fixed (F : Label → KWFprime255.Fprime →ₗ[ℝ] KWFprime255.Fprime) (hF : PiFChart F)
    (n : Label) (f : KWFprime255.Fprime) : F n (F n f) = F n f := by
  obtain ⟨U,hc,_,he,_⟩ := f.property
  have hi (s : ℝ) (hs : s ∈ band) : IntegrableOn (fun z => Fchart f (MWLitSpModeContract784.cellPoint z s))
      (univ.pi (fun _ : Fin 3 => Ioo (-3:ℝ) 3)) := by
    have hi' := CubeOrthogonality1160.integrableOn_Q_of_continuous 3 (slice_cont U hc hs)
    rw [CubeOrthogonality1160.Q_eq] at hi'
    apply hi'.congr
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))] with z hz
    exact ((congrArg U (cellPoint_eq z s)).symm).trans (he (MWLitOriginalXprimeSliceIntegrability910.cellPoint_mem_Q0box hz hs))
  apply output_ext
  intro p hp
  unfold Fchart
  rw [hF _ _ p hp,hF n f p hp]
  have e := MWLitPairedProjectionOrthogonality910.modeProj_orth n n (Fchart f) hi hp
  simp only [or_true,true_or,if_true,eq_self] at e
  change modeProjFun n (Fchart (F n f)) p = _
  exact (represented_moment n (fun q hq => (hF n f q hq).symm) p hp.2).trans
    ((represented_moment n (Set.eqOn_refl (modeProjFun n (Fchart f)) _) p hp.2).symm.trans e)

theorem forcing_profile (F : Label → KWFprime255.Fprime →ₗ[ℝ] KWFprime255.Fprime) (hF : PiFChart F)
    (n : Label) (f : KWFprime255.Fprime) :
    ∃ g : ℝ → ModeState, ModeAdmissible n g ∧
      (∃ C : ℝ, 0≤C ∧ ModeProfileRhoBound C (fun s => s • g s)) ∧
      EqOn (Fchart (F n f)) (embedModeProfile n g) Q := by
  obtain ⟨U,hc,_,he,C,hC,hR⟩ := f.property
  let W := fun p : Point => p 3 • U p
  have hW : ContinuousOn W KWMW272.Slab := (continuous_apply (3:Fin 4)).continuousOn.smul hc
  obtain ⟨t,ht⟩ := all_samples n
  let g := pair (moment n 0 U) (fun s => if n=0 then 0 else moment n t U s)
  have h0 : ModeAdmissible n g := by intro hn s; simp [g,pair,hn]
  refine ⟨g,h0,⟨2*C,by positivity,?_⟩,fun p hp => ?_⟩
  · let gw := pair (moment n 0 W) (fun s => if n=0 then 0 else moment n t W s)
    have e : (fun s => s • g s) = gw := by
      funext s i
      fin_cases i <;> by_cases hn : n=0 <;> simp [W,g,gw,pair,weight_height,hn]
    rw [e]
    apply paired_bound (by positivity : 0≤2*C) (moment_bound n 0 W hW hC hR)
    by_cases hn : n=0
    · simp only [if_pos hn]
      exact ⟨fun _ _ => by simp; positivity,fun s hs r _ _ => by
        simp only [sub_self,norm_zero]; exact mul_nonneg (by positivity)
          (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hs.1.le) _)⟩
    · simpa only [if_neg hn] using moment_bound n t W hW hC hR
  · unfold Fchart
    rw [hF _ _ _ hp,represented_moment n he p hp.2,← ht U hc p hp.2]
    change candidate n t U p = embedModeProfile n (pair _ _) p
    rw [← lift_embed]
    by_cases hn : n=0
    · subst n; simp [candidate,lift,MWLitSpModeLiftRhoBoundLean790.phase_zero]
    · simp only [if_neg hn,candidate]

end Input3ModeSurjectivity
