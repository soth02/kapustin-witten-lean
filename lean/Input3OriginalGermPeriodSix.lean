import Input3CompressedModeReadout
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

def shrink (k : ℕ) (p : Point) := (mag k)⁻¹ • p

theorem undo (k : ℕ) (p : Point) : mag k • shrink k p=p := by
  simp only [shrink,smul_smul,mul_inv_cancel₀ (mag_pos k).ne',one_smul]

theorem shrink_cell {k : ℕ} {p : Point} (hp : p∈Q0box k) : shrink k p∈Q0box 0 := by
  have hm : (mag k)⁻¹=Input3WeightedDilation.scale k := by
    change (a k/3)⁻¹=a 0/a k
    norm_num [a]
  simpa only [shrink,hm] using Input3WeightedDilation.scale_cell k hp

theorem compressed_tube {k : ℕ} {Ω : Set Point} (hΩ : HeightPatch Ω) {u : MState k} {P F : Point→St}
    {d : ℝ} (hd : 0<d) (ht : ∀ p∈Slab∩Metric.thickening d Ω, P p=lift k u p ∧ F p=0 ∧ p∈Q0box k) :
    ∃ D : ℝ, 0<D ∧ ∀ p∈Ω, ∀ q∈Slab, dist q (shrink k p)<D →
      compress k P q=lift k u (mag k • q) ∧ mag k • compress k F q=0 ∧ q∈Q0box 0 := by
  let D := min d 1/mag k
  refine ⟨D,div_pos (lt_min hd zero_lt_one) (mag_pos k),?_⟩
  intro p hp q hq hclose
  have dist_eq : dist (mag k • q) p=mag k*dist q (shrink k p) := by
    nth_rw 1 [←undo k p]
    exact Input3WeightedDilation.scale_dist (mag_pos k).le .. 
  have hnear : dist (mag k • q) p<min d 1 := by
    rw [dist_eq,mul_comm]
    exact (lt_div_iff₀ (mag_pos k)).mp hclose
  have hy0 : 0<(mag k • q) 3 := mul_pos (mag_pos k) hq.1
  have hcoord : |(mag k • q) 3-p 3|≤dist (mag k • q) p := by
    simpa only [dist_eq_norm,Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (mag k • q-p) (3:Fin 4)
  have hy : (mag k • q) 3<2 := by linarith [(abs_le.mp hcoord).2,hnear.trans_le (min_le_right d 1),(hΩ p hp).2]
  have h3 : (mag k • q) 3<3 := by linarith
  have H := ht _ ⟨⟨hy0,by linarith⟩,Metric.mem_thickening_iff.mpr ⟨p,hp,hnear.trans_le (min_le_left ..)⟩⟩
  have eq (V : Point→St) : compress k V q=V (mag k • q) := if_pos h3
  refine ⟨(eq P).trans H.1,by rw [eq,H.2.1,smul_zero],?_⟩
  have hh := shrink_cell H.2.2
  simpa only [shrink,smul_smul,inv_mul_cancel₀ (mag_pos k).ne',one_smul] using hh

/-- Every period of the original local station is represented by a single period-six
physical Green integral with a continuous integrable source separated from the patch.
The uniform tube includes cell-face clearance in the compressed physical chart. -/
theorem period_six {k : ℕ} {lam : ℝ} {Ω U : Set Point} {Qstar : Set KWTargetApproximation.BoundaryPoint}
    (hl : -1<lam) (hQ : IsCompact Qstar) (hp : HeightPatch U)
    (hproj : ∀ p∈U, KWTargetApproximation.boundaryPoint p∈Qstar)
    (c : KWA3OrdinaryStep.OrdinaryCutoff Ω U (1/3)) (hc : KWHremLocal363.CutoffP3 Qstar c.chi)
    (hb : Ω⊆Q0box k) {u : MState k} (hu : u∈XlamS1 k lam)
    (hV : Input3RemoteFlag.Vanishes k U (PhysLm0 k u)) :
    ∃ (V G : Point→St) (D : ℝ), 0<D ∧ DifferentiableOn ℝ V Slab ∧ PeriodicInterior 0 V ∧
      ContinuousOn G Slab ∧ IntegrableOn G (Q0box 0) ∧ EqOn (lphysSlab V) G (Q0box 0) ∧
      (∀ p∈U, ∀ q∈Slab, dist q (shrink k p)<D → V q=lift k u (mag k • q) ∧ G q=0 ∧ q∈Q0box 0) ∧
      ∀ y : ℝ, 0<y → y≤3 → ∀ n : Label, ∀ i : Fin 24, profile 0 V y n i =
        (∫ s in (0:ℝ)..y, (branch true 0 n y s).mulVec (forcingModes 0 n G s) i) +
        (∫ s in y..3, (branch false 0 n y s).mulVec (forcingModes 0 n G s) i) := by
  obtain ⟨P,F,d,hd,hP,hper,hF,hI,hE,hT,h2,h2F,⟨s,hs,hz,hsmall⟩,_⟩ :=
    representation hl hQ hp hproj c hc hb hu hV
  obtain ⟨D,hD,hT'⟩ := compressed_tube hp hd hT
  let V := compress k P
  let G := fun p => mag k • compress k F p
  have hV' : DifferentiableOn ℝ V Slab := compress_diff hP h2
  have hper' : PeriodicInterior 0 V := compress_per hper
  have hc' : ContinuousOn G Slab := continuousOn_const.smul (compress_cont hF h2F)
  have hI' : IntegrableOn G (Q0box 0) := compress_integrable hF h2F hI
  have he' : EqOn (lphysSlab V) G (Q0box 0) := compress_equation hP h2 hE
  refine ⟨V,G,D,hD,hV',hper',hc',hI',he',hT',?_⟩
  intro y hy hy3 n i
  obtain ⟨hs',hz',hf'⟩ := compressed_good hs hz hsmall
  have H := Input3ForcedFlux.physical_green hV' hper' hc' hI' he' n hs' hz' (hf' n) hy hy3 (by norm_num) i
  have h3 (x : Space) : V (pt x 3)=0 := by
    apply trim_high h2
    change 2≤mag k*3
    linarith [mag_ge_one k]
  have z : profile 0 V 3 n=0 := by
    funext l
    simp only [profile,Input3AllPeriodSeparation.chartCoefficient,Input3AllPeriodSeparation.coefficient,
      h3,map_zero,mul_zero,integral_zero,Pi.zero_apply]
  simpa only [z,Matrix.mulVec_zero,Pi.zero_apply,sub_zero] using H

end Input3LocalGreen
