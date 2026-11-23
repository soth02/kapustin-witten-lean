import Input3CollarPhysical
import Input3SourceBand

open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel
set_option autoImplicit false
noncomputable section
namespace Input3SourceCollars

theorem finite_cell : volume sourceCell < ⊤ := by
  let box : Set Point := Icc (fun _ => (-4:ℝ)) (fun _ => (4:ℝ))
  have hbox : sourceCell ⊆ box := by
    intro q hq
    obtain ⟨hr,hy,hy4⟩ := hq
    have h0 : -3 ≤ q 0 ∧ q 0 < 3 := hr 0
    have h1 : -3 ≤ q 1 ∧ q 1 < 3 := hr 1
    have h2 : -3 ≤ q 2 ∧ q 2 < 3 := hr 2
    change 0<q 3 at hy
    change q 3<4 at hy4
    change (∀ j, -4 ≤ q j) ∧ (∀ j, q j ≤ 4)
    constructor <;> intro j <;> fin_cases j <;> dsimp <;> linarith
  exact (measure_mono hbox).trans_lt isCompact_Icc.measure_lt_top

theorem weighted_of_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    (g : Point → V) (hg : Measurable g) {A : Set Point} (hA : MeasurableSet A)
    (M : ℝ) (hm : ∀ᵐ q ∂volume.restrict (A ∩ sourceCell), (q 3)⁻¹*‖g q‖ ≤ M) :
    IntegrableOn g A sourceMeasure := by
  unfold IntegrableOn sourceMeasure
  rw [restrict_withDensity hA,Measure.restrict_restrict hA]
  apply (integrable_withDensity_iff_integrable_smul'
    (ENNReal.measurable_ofReal.comp (measurable_pi_apply (3:Fin 4)).inv)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).2
  have hv : volume (A ∩ sourceCell) < ⊤ := (measure_mono inter_subset_right).trans_lt finite_cell
  have hc : IntegrableOn (fun _ : Point => M) (A ∩ sourceCell) volume := integrableOn_const.2 (Or.inr hv)
  refine hc.mono' ((ENNReal.measurable_toReal.comp
    (ENNReal.measurable_ofReal.comp (measurable_pi_apply (3:Fin 4)).inv)).aestronglyMeasurable.smul
      hg.aestronglyMeasurable) ?_
  filter_upwards [hm,ae_restrict_mem (hA.inter Input3SourceBand.cell_meas)] with q h hq
  have hy : 0 ≤ (q 3)⁻¹ := inv_nonneg.mpr hq.2.2.1.le
  simpa only [Function.comp_apply,norm_smul,Real.norm_eq_abs,ENNReal.toReal_ofReal hy,abs_of_nonneg hy] using h

/-- Both source-boundary collar integrals with the literal unnormalized ds/s measure. -/
theorem psi_integrable (p : Point) (hp : p ∈ KWMW272.Slab) (h : Point → KWFmu370.St)
    (hc : ContinuousOn h KWMW272.Slab) (M : ℝ)
    (hb : ∀ᵐ q ∂volume.restrict sourceCell, ‖h q‖ ≤ M) (i : Fin 5) :
    IntegrableOn (psi i h p) {q | q 3 ≤ p 3/2} sourceMeasure ∧
    IntegrableOn (psi i h p) {q | (4+p 3)/2 ≤ q 3} sourceMeasure := by
  obtain ⟨C,hC,H⟩ := Input3CollarPhysical.bounds p hp
  have hmeas := psi_measurable i h hc p
  have bnd (q : Point) (hB : ‖h q‖ ≤ M) :
      ‖psi i h p q‖ ≤ ‖physical i p q‖*(M+‖h p‖) := by
    have hh := norm_sub_le (h q) (h p)
    exact ((physical i p q).le_opNorm (h q-h p)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  have hr (A : Set Point) : ∀ᵐ q ∂volume.restrict (A ∩ sourceCell), ‖h q‖ ≤ M :=
    hb.filter_mono (ae_mono (Measure.restrict_mono_set _ inter_subset_right))
  constructor
  · let A := {q : Point | q 3 ≤ p 3/2}
    have hA : MeasurableSet A := measurableSet_le (measurable_pi_apply _) measurable_const
    apply weighted_of_bound _ hmeas hA (C*(M+‖h p‖))
    filter_upwards [hr A,ae_restrict_mem (hA.inter Input3SourceBand.cell_meas)] with q hB hq
    have hs : q ∈ KWMW272.Slab := hq.2.2
    have hM : 0 ≤ M+‖h p‖ := by linarith [norm_nonneg (h q),norm_nonneg (h p)]
    have bound := (bnd q hB).trans (mul_le_mul_of_nonneg_right ((H i q hs).1 hq.1) hM)
    calc
      _ ≤ (q 3)⁻¹*(q 3*C*(M+‖h p‖)) := mul_le_mul_of_nonneg_left bound (inv_nonneg.mpr hs.1.le)
      _ = _ := by field_simp [hs.1.ne']; ring
  · let A := {q : Point | (4+p 3)/2 ≤ q 3}
    have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_pi_apply _)
    apply weighted_of_bound _ hmeas hA (C*(M+‖h p‖))
    filter_upwards [hr A,ae_restrict_mem (hA.inter Input3SourceBand.cell_meas)] with q hB hq
    have hs : q ∈ KWMW272.Slab := hq.2.2
    have hM : 0 ≤ M+‖h p‖ := by linarith [norm_nonneg (h q),norm_nonneg (h p)]
    have hheight : (1:ℝ) ≤ q 3 := by have hh : (4+p 3)/2 ≤ q 3 := hq.1; linarith [hp.1]
    have hi : (q 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hheight
    have bound := (bnd q hB).trans (mul_le_mul_of_nonneg_right ((H i q hs).2 hq.1) hM)
    simpa only [one_mul] using mul_le_mul hi bound (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

end Input3SourceCollars
