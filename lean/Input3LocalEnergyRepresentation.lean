import Input3PhysicalCellExtension
import Input3LocalizedGoodSlices
import Input3RemoteCommutator
open Set Filter MeasureTheory KWTargetPerturbation KWA3HolderSpace KWMW268 KWMW272 KWOneSided419 KWL0321 KWGraph545 KWFmu370
open Input3AllPeriodSeparation (profile Label Space)
open Input3OriginalProjectors (band)
open Input3AllPeriod (branch)
open Input3PhysicalKernel (pt pt_height)
open Input3ForcedFlux (forcingModes)
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
open scoped Topology Interval
set_option autoImplicit false
noncomputable section
namespace Input3LocalGreen

theorem cutoff_bound {η : Point→ℝ} (hc : Continuous η) (hs : HasCompactSupport η) :
    ∃ A : ℝ, 0≤A ∧ ∀ p, ‖η p‖≤A := by
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 A,le_max_left ..,fun p => ?_⟩
  by_cases h : p∈tsupport η
  · exact (hA p h).trans (le_max_right ..)
  · rw [show η p=0 from by_contra (fun hn => h (subset_closure (show p∈Function.support η from hn))),norm_zero]
    exact le_max_left .. 

/-- Every state in the actual local-germ problem agrees on a uniform neighborhood with
a differentiable periodic field whose Fourier coefficients have the pure inhomogeneous
Green representation. The continuous L¹ forcing vanishes throughout that neighborhood. -/
theorem representation {k : ℕ} {lam : ℝ} {Ω U : Set Point} {Qstar : Set KWTargetApproximation.BoundaryPoint}
    (hl : -1<lam) (hQ : IsCompact Qstar) (hp : HeightPatch U)
    (hproj : ∀ p∈U, KWTargetApproximation.boundaryPoint p∈Qstar)
    (c : KWA3OrdinaryStep.OrdinaryCutoff Ω U (1/3)) (hc : KWHremLocal363.CutoffP3 Qstar c.chi)
    (hb : Ω⊆Q0box k) {u : MState k} (hu : u∈XlamS1 k lam)
    (hV : Input3RemoteFlag.Vanishes k U (PhysLm0 k u)) :
    ∃ (P F : Point→St) (d : ℝ), 0<d ∧ DifferentiableOn ℝ P Slab ∧ PeriodicInterior k P ∧
      ContinuousOn F Slab ∧ IntegrableOn F (Q0box k) ∧ EqOn (lphysSlab P) F (Q0box k) ∧
      (∀ p∈Slab∩Metric.thickening d U, P p=lift k u p ∧ F p=0 ∧ p∈Q0box k) ∧
      (∀ p∈Slab, 2≤p 3 → P p=0) ∧
      (∀ p∈Slab, 2≤p 3 → F p=0) ∧
      (∃ s : ℕ→ℝ, (∀ j,s j∈Ioo 0 1) ∧ Tendsto s atTop (𝓝[>] 0) ∧
        ∀ n : Label, Tendsto (fun j => ((s j:ℝ):ℂ) • profile k P (s j) n) atTop (𝓝 0)) ∧
      ∀ y : ℝ, 0<y → y≤3 → ∀ n : Label, ∀ i : Fin 24, profile k P y n i =
        (∫ s in (0:ℝ)..y, (branch true k n y s).mulVec (forcingModes k n F s) i) +
        (∫ s in y..3, (branch false k n y s).mulVec (forcingModes k n F s) i) := by
  obtain ⟨η,d,B,hη,hcomp,hd,_,hs,ht,hF,hB,he⟩ := Input3RemoteFloor.localized hQ hp hproj c hc hb hu hV
  let W := fun p : Point => η p • lift k u p
  let P := tile k W
  let F := Input3RemoteFloor.firstOrderTerm η (lift k u)
  have nz {p : Point} (h : η p≠0) : p∈tsupport η := subset_closure (show p∈Function.support η from h)
  have cell : CellSupport k W := by
    intro p hS hq
    have hz : η p=0 := by_contra (fun e => hq (hs p ⟨hS,nz e⟩).1)
    simp only [W,hz,zero_smul]
  have hP : DifferentiableOn ℝ P Slab := tile_diff cell ((hη.differentiable (by simp)).differentiableOn.smul hu.1)
  have hper : PeriodicInterior k P := tile_per k W
  have eq : EqOn P W (Q0box k) := tile_eq cell
  have hI := Input3ForcedFlux.source_L1_of_energy hl hu hF (fun p _ => hB p)
  have hE : EqOn (lphysSlab P) F (Q0box k) := by
    intro p hq
    have ep := Filter.eventuallyEq_of_mem ((KWMW268Seam.Q0box_open k).mem_nhds hq) eq
    simpa only [lphysSlab,ep.fderiv_eq,eq hq] using he hq.2
  have htop {s : ℝ} (h2 : 2≤s) (h4 : s<4) (p : Point) (hy : p 3=s) : P p=0 := by
    apply tile_slice_zero (b:=s) _ hy
    intro q hq
    have es : q∈Slab := ⟨by rw [hq];linarith,by rw [hq];exact h4⟩
    have hh : η q=0 := by
      by_contra e
      have q2 := (hs q ⟨es,nz e⟩).2
      linarith
    simp only [W,hh,zero_smul]
  obtain ⟨A,hA,ha⟩ := cutoff_bound hη.continuous hcomp
  obtain ⟨s,hs',hz,hsmall⟩ := localized_good hl.le hu hA (U:=P) (fun p hq => by
    rw [eq hq];exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (ha p) (norm_nonneg _)))
  refine ⟨P,F,d,hd,hP,hper,hF,hI,hE,?_,fun p hS h2 => htop h2 hS.2 p rfl,?_,⟨s,hs',hz,hsmall⟩,?_⟩
  · intro p h
    have hηp := ht p h.2
    have hq := (hs p ⟨h.1,nz (by rw [hηp.1];norm_num)⟩).1
    exact ⟨(eq hq).trans (by simp only [W,hηp.1,one_smul]),hηp.2,hq⟩
  · intro p hS h2
    have e : p∉tsupport η := fun hh => (not_lt.mpr h2) (hs p ⟨hS,hh⟩).2
    simp only [F,Input3RemoteFloor.firstOrderTerm,fderiv_of_not_mem_tsupport ℝ e,
      ContinuousLinearMap.zero_apply,zero_smul,Finset.sum_const_zero,map_zero]
  · intro y hy hy3 n i
    have H := Input3ForcedFlux.physical_green hP hper hF hI hE n (fun j => (hs' j).1) hz (hsmall n) hy hy3 (by norm_num) i
    have h3 (x : Space) : P (pt x 3)=0 := htop (by norm_num) (by norm_num) _ (pt_height ..)
    have z : profile k P 3 n=0 := by
      funext l
      simp only [profile,Input3AllPeriodSeparation.chartCoefficient,Input3AllPeriodSeparation.coefficient,
        h3,map_zero,mul_zero,integral_zero,Pi.zero_apply]
    simpa only [z,Matrix.mulVec_zero,Pi.zero_apply,sub_zero] using H

end Input3LocalGreen
