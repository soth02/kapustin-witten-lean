import Input3MaskedGreenSlice
open Set Filter MeasureTheory CubeOrthogonality1160 Input3AllPeriodSeparation
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370
open GmOffDiagSym159 GmOffDiagOverlap159 GmAffineEntrySumNorm1301 Input3SeparatedKernel
open Input3AllPeriod (branch)
open Input3SourceModes (coord)
open scoped Topology Matrix
set_option autoImplicit false
noncomputable section
namespace Input3MaskedGreen

def packMap (j : Fin 24) : St →L[ℝ] ℂ :=
  ∑ l : Fin 24, (cR (KWXprimeU0.M 3).transpose j l) • coord l

theorem packMap_apply (j : Fin 24) (v : St) : packMap j v=packed v j := by
  simp only [packMap,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,packed,Matrix.mulVec,dotProduct]

theorem coeff_bound (n : Label) {y : ℝ} (hy : y∈Input3OriginalProjectors.band) (i j : Fin 24) :
    ∃ B : ℝ, ∀ s∈Input3OriginalProjectors.band, ‖coeff 0 y s n i j‖≤B := by
  obtain ⟨C,hC,h⟩ := Input3ForcedFlux.lower_bound 0 n
  have hk : ContinuousOn (fun s => branch false 0 n y s i j) (Icc y 4) := fun s hs =>
    (Input3AllPeriod.source_deriv false 0 n y (hy.1.trans_le hs.1) i j).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
  refine ⟨max (max C D) ‖coeff 0 y y n i j‖,fun s hs => ?_⟩
  rcases lt_trichotomy s y with hsy|rfl|hsy
  · apply (le_trans ?_ (le_max_left C D)).trans (le_max_left ..)
    have eq : coeff 0 y s n=branch true 0 n y s := by
      simp [Input3AllPeriod.branch_zero_period,coeff,mult,hsy.le]
    rw [eq]
    exact (Input3UniformModes.entry_le _ i j).trans (h hy ⟨hs.1,hsy⟩)
  · exact le_max_right .. 
  · apply (le_trans ?_ (le_max_right C D)).trans (le_max_left ..)
    have eq : coeff 0 y s n=branch false 0 n y s := by
      simp [Input3AllPeriod.branch_zero_period,coeff,mult,not_le.mpr hsy]
    rw [eq]
    exact hD s ⟨hsy.le,hs.2.le⟩

theorem coeff_meas (n : Label) (y : ℝ) (i j : Fin 24) :
    AEStronglyMeasurable (fun p : Point => coeff 0 y (p 3) n i j) (volume.restrict (Q0box 0)) := by
  let E := fun (side : Bool) (p : Point) => branch side 0 n y (p 3) i j
  have hc (side : Bool) : ContinuousOn (E side) (Q0box 0) := fun p hp =>
    (((Input3AllPeriod.source_deriv side 0 n y hp.2.1 i j).continuousAt).comp (f:=fun z : Point => z 3) (continuous_apply (3:Fin 4)).continuousAt).continuousWithinAt
  let A := {p : Point | p 3≤y}
  have hm : MeasurableSet A := measurableSet_le (measurable_pi_apply _) measurable_const
  have eq : (fun p : Point => coeff 0 y (p 3) n i j)=A.piecewise (E true) (E false) := by
    funext p
    by_cases h : p 3≤y
    · simp only [Set.piecewise,if_pos (show p∈A from h),E,Input3AllPeriod.branch_zero_period,coeff,mult,if_pos rfl,if_pos h,Bool.true_eq,if_true]
    · simp only [Set.piecewise,if_neg (show p∉A from h),E,Input3AllPeriod.branch_zero_period,coeff,mult,if_pos rfl,if_neg h,Bool.false_eq_true,if_false,if_true]
  rw [eq]
  have H (side : Bool) := (hc side).aestronglyMeasurable (μ:=volume) (KWMW268Seam.Q0box_open 0).measurableSet
  exact AEStronglyMeasurable.piecewise hm (H true).restrict (H false).restrict

end Input3MaskedGreen
