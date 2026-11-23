import Input3PhysicalInteriorGreen
open Set Filter MeasureTheory KWTargetPerturbation KWMW268 KWMW272 KWFmu370
open Input3AllPeriodSeparation (profile Label Space phase_norm)
open Input3OriginalProjectors (band)
open Input3PhysicalKernel (pt pt_height)
open Input3EnergyDivergence (normalization slice_integral_cont character)
open Input3SourceModes (coord)
open CubeOrthogonality1160 (Q)
open GmOffDiagSym159 (M24)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3ForcedFlux

theorem mode_cont {k : ℕ} {F : Point→St} (hc : ContinuousOn F Slab) (n : Label) (i : Fin 24) :
    ContinuousOn (fun t => profile k F t n i) band := by
  intro t ht
  simp_rw [←source_read]
  exact (continuousAt_const.mul (slice_integral_cont k (source_cont k n i hc) ht)).continuousWithinAt

theorem mode_L1 {k : ℕ} {F : Point→St} (hc : ContinuousOn F Slab) (hF : IntegrableOn F (Q0box k))
    (n : Label) (i : Fin 24) : IntegrableOn (fun t => profile k F t n i) band := by
  have hm := (KWMW268Seam.Q0box_open k).measurableSet
  have hrow : IntegrableOn (sourceRow k n i F) (Q0box k) := by
    apply (hF.norm.const_mul ‖coord i‖).mono'
      (((source_cont k n i hc).mono (fun _ hp => hp.2)).aestronglyMeasurable hm)
    filter_upwards with p
    rw [sourceRow,norm_mul,character,phase_norm (a_pos k),one_mul]
    exact (coord i).le_opNorm _
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm
  have he (z : ℝ × Space) : E z=pt z.2 z.1 := Fin.insertNth_last' ..
  have ep : E ⁻¹' Q0box k=band ×ˢ Q (a k) := by
    ext z
    change E z∈Q0box k ↔ z.1∈band ∧ z.2∈Q (a k)
    rw [he]
    simp only [Q0box,mem_setOf_eq,pt_height,pt,Fin.snoc_castSucc,Q,mem_Ioo, and_comm]
    rfl
  have h := (hmp.integrableOn_comp_preimage E.measurableEmbedding).mpr hrow
  rw [ep] at h
  change Integrable (sourceRow k n i F ∘ E) (((volume : Measure ℝ).prod volume).restrict (band ×ˢ Q (a k))) at h
  rw [←Measure.prod_restrict] at h
  have H := h.integral_prod_left.const_mul (normalization k)
  simpa only [Function.comp_def,he,source_read] using H

theorem matrix_modes (M : M24) {k : ℕ} {F : Point→St} (hc : ContinuousOn F Slab)
    (hF : IntegrableOn F (Q0box k)) (n : Label) :
    ContinuousOn (fun s => M.mulVec (profile k F s n)) band ∧
      ∀ i, IntegrableOn (fun s => M.mulVec (profile k F s n) i) band := by
  constructor
  · apply continuousOn_pi.mpr
    intro i
    change ContinuousOn (fun s => ∑ j : Fin 24, M i j*profile k F s n j) band
    exact continuousOn_finset_sum _ (fun l _ => continuousOn_const.mul (mode_cont hc n l))
  · intro i
    change Integrable (fun s : ℝ => ∑ j : Fin 24, M i j*profile k F s n j) (volume.restrict band)
    exact integrable_finset_sum (μ:=volume.restrict band) Finset.univ (fun l _ => (mode_L1 hc hF n l).const_mul (M i l))

end Input3ForcedFlux
