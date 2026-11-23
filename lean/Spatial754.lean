import Halfline754
import Mathlib.MeasureTheory.Integral.Prod
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter intervalIntegral
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWSequential713
open scoped ENNReal Topology
namespace KerRealStep5A5Completion754
abbrev Horizontal := Fin 2 → ℝ
noncomputable def heightEquiv : SpatialPoint ≃ᵐ (ℝ × Horizontal) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
noncomputable def insertHeight (p : ℝ × Horizontal) : SpatialPoint := ![p.2 0, p.2 1, p.1]
theorem heightEquiv_symm (p : ℝ × Horizontal) : heightEquiv.symm p = insertHeight p := by
  change Fin.insertNth (Fin.last 2) p.1 p.2 = insertHeight p
  rw [Fin.insertNth_last]
  ext i
  fin_cases i <;> rfl
theorem height_preimage : heightEquiv.symm ⁻¹' spatialH = Ioi 0 ×ˢ (univ : Set Horizontal) := by
  ext p
  rw [mem_preimage, heightEquiv_symm]
  simp [spatialH, insertHeight]
theorem height_measurePreserving : MeasurePreserving heightEquiv.symm
    (rayMeasure.prod (volume : Measure Horizontal)) spatialMeasure := by
  have h : MeasurePreserving heightEquiv.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have hr := h.restrict_preimage_emb heightEquiv.symm.measurableEmbedding spatialH
  rw [height_preimage] at hr
  simpa only [spatialMeasure, rayMeasure, Measure.restrict_prod_eq_prod_univ] using hr

theorem primitive_stronglyMeasurable {n : ℕ}
    (E : SpatialPoint → EuclideanSpace ℝ (Fin n)) (hE : StronglyMeasurable E) :
    StronglyMeasurable (primitive E) := by
  have hl : Measurable (fun p : SpatialPoint × ℝ => liftHeight p.1 p.2) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp [liftHeight] <;> fun_prop
  have he : StronglyMeasurable (fun p : SpatialPoint × ℝ => E (liftHeight p.1 p.2)) :=
    hE.comp_measurable hl
  have hm1 : MeasurableSet {p : SpatialPoint × ℝ | 0 < p.2 ∧ p.2 ≤ p.1 2} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd ((measurable_pi_apply 2).comp measurable_fst))
  have hm2 : MeasurableSet {p : SpatialPoint × ℝ | p.1 2 < p.2 ∧ p.2 ≤ 0} :=
    (measurableSet_lt ((measurable_pi_apply 2).comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have h1 := (he.indicator hm1).integral_prod_right' (ν := (volume : Measure ℝ))
  have h2 := (he.indicator hm2).integral_prod_right' (ν := (volume : Measure ℝ))
  have hdiff := h1.sub h2
  convert hdiff using 1
  funext z
  simp only [primitive, intervalIntegral]
  congr 1 <;> rw [← MeasureTheory.integral_indicator measurableSet_Ioc] <;> rfl

noncomputable def spatialEquiv : SpatialPoint ≃ᵐ (Horizontal × ℝ) :=
  heightEquiv.trans (MeasurableEquiv.prodComm : (ℝ × Horizontal) ≃ᵐ (Horizontal × ℝ))
theorem spatialEquiv_symm (p : Horizontal × ℝ) : spatialEquiv.symm p = insertHeight (p.2, p.1) :=
  heightEquiv_symm _
theorem spatial_measurePreserving : MeasurePreserving spatialEquiv.symm
    ((volume : Measure Horizontal).prod rayMeasure) spatialMeasure := by
  exact height_measurePreserving.comp
    (Measure.measurePreserving_swap (μ := (volume : Measure Horizontal)) (ν := rayMeasure))

/-- Fibrewise integration respects equality for the actual three-dimensional
restricted measure, including arbitrary changes on exceptional fibres. -/
theorem primitive_congr_ae {n : ℕ} {E F : SpatialPoint → EuclideanSpace ℝ (Fin n)}
    (hEF : E =ᵐ[spatialMeasure] F) : primitive E =ᵐ[spatialMeasure] primitive F := by
  have hp := spatial_measurePreserving.quasiMeasurePreserving.ae hEF
  have hx := Measure.ae_ae_of_ae_prod hp
  have hall := (Measure.quasiMeasurePreserving_fst (ν := rayMeasure)).ae hx
  have hy := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Horizontal)) (ν := rayMeasure)).ae
    (ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))))
  have hout : (primitive E ∘ spatialEquiv.symm) =ᵐ[volume.prod rayMeasure]
      primitive F ∘ spatialEquiv.symm := by
    filter_upwards [hall, hy] with p hp hy
    have hpf : (fun s => E (insertHeight (s, p.1))) =ᵐ[rayMeasure]
        (fun s => F (insertHeight (s, p.1))) := by
      simpa only [spatialEquiv_symm] using hp
    change primitive E (spatialEquiv.symm p) = primitive F (spatialEquiv.symm p)
    rw [spatialEquiv_symm]
    exact ray_integral_congr hpf (show 0 < p.2 from hy).le
  rw [← spatial_measurePreserving.map_eq]
  exact spatialEquiv.symm.measurableEmbedding.ae_map_iff.mpr hout

/-- Sub-lemma (c), on the literal spatialMeasure rather than a product surrogate. -/
theorem primitive_aestronglyMeasurable {n : ℕ}
    (E : SpatialPoint → EuclideanSpace ℝ (Fin n)) (hE : AEStronglyMeasurable E spatialMeasure) :
    AEStronglyMeasurable (primitive E) spatialMeasure := by
  exact (primitive_stronglyMeasurable (hE.mk E) hE.stronglyMeasurable_mk).aestronglyMeasurable.congr
    (primitive_congr_ae hE.ae_eq_mk).symm

end KerRealStep5A5Completion754
