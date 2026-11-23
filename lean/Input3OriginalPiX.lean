import Input3ProjectedMember

open KWTargetPerturbation KWXprimeU1 Set MeasureTheory
open Input3FiniteChart (Space)
open Input3PhysicalKernel (pt pt_height)
open Input3ImageData (chart)
open Input3FiniteDimg (ProjectionChart)
open KWFmu370 (St)
open MWLitSpModeContract784 (modeKernel modeProjFun cellPoint phase)
set_option autoImplicit false
noncomputable section
namespace Input3OriginalProjectors

theorem cellPoint_eq (z : Space) (y : ℝ) : cellPoint z y = pt z y := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact (MWLitPairedProjectionOrthogonality910.cellPoint_three z y).trans (pt_height z y).symm
  · rw [MWLitPairedProjectionOrthogonality910.cellPoint_castSucc]
    simp [pt,Fin.snoc_castSucc]

theorem projected_moment (n : Label) (U : Point → St) (u : Xprime) (hU : EqOn U (chart u) Q)
    (p : Point) (hs : p 3 ∈ band) :
    modeProjFun n (chart u) p = moment n (fun j => p j.castSucc) U (p 3) := by
  unfold modeProjFun moment
  rw [cell,CubeOrthogonality1160.Q_eq]
  congr 1
  apply setIntegral_congr_fun (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))
  intro z hz
  change weight n (fun j => p j.castSucc) z • chart u (cellPoint z (p 3)) = _
  rw [← hU (MWLitOriginalXprimeSliceIntegrability910.cellPoint_mem_Q0box hz hs),cellPoint_eq]

theorem projected_sample (n : Label) (U : Point → St) (u : Xprime) (hU : EqOn U (chart u) Q)
    (x : Space) {s : ℝ} (hs : s ∈ band) : modeProjFun n (chart u) (pt x s) = moment n x U s := by
  have e := projected_moment n U u hU (pt x s) ((pt_height x s) ▸ hs)
  simpa only [pt_height,pt,Fin.snoc_castSucc] using e

theorem candidate_chart (n : Label) (U : Point → St) (u : Xprime) (hU : EqOn U (chart u) Q) :
    ∃ t : Space, EqOn (candidate n t U) (modeProjFun n (chart u)) Q := by
  by_cases hn : n=0
  · subst n
    refine ⟨0,fun p hp => ?_⟩
    rw [projected_moment 0 U u hU p hp.2]
    simp [candidate,lift,MWLitSpModeLiftRhoBoundLean790.phase_zero, moment,weight,modeKernel]
  · obtain ⟨t,htQ,ht⟩ := Input3FiniteChart.interior_quarter n hn
    refine ⟨t,fun p hp => ?_⟩
    have e := Input3FiniteChart.projection_two_samples u hn htQ ht p hp
    change modeProjFun n (chart u) p =
      Real.cos (phase n p) • modeProjFun n (chart u) (pt 0 (p 3)) +
      Real.sin (phase n p) • modeProjFun n (chart u) (pt t (p 3)) at e
    rw [projected_sample n U u hU 0 hp.2,projected_sample n U u hU t hp.2] at e
    exact e.symm

/-- The original Written 893/895 input chart law with an actual linear family
on the 292 Xprime. No projected-membership or chart existence premise is retained. -/
theorem exists_projectors : ∃ PiX : Label → Xprime →ₗ[ℝ] Xprime, ProjectionChart PiX := by
  apply assemble
  intro n u
  obtain ⟨U,hc,_,he,⟨C,hC,hU,hD⟩,ht⟩ := u.property
  obtain ⟨t,hchart⟩ := candidate_chart n U u he
  obtain ⟨v,hv,hX⟩ := candidate_member n t U hc hC hU (hD 3) ht
  exact ⟨v,hv.trans hchart,hX⟩

end Input3OriginalProjectors
