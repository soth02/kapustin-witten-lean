import Input3SourceCharacter

open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3SeparatedKernel
noncomputable section
namespace Input3SourceModes

private noncomputable abbrev E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm

private theorem assemble (p : ℝ × Tangent) : E p = pt p.2 p.1 := Fin.insertNth_last' _ _

private theorem source_preimage : E ⁻¹' sourceCell = Ioo (0:ℝ) 4 ×ˢ Dcell := by
  ext z
  change E z ∈ sourceCell ↔ z.1 ∈ Ioo 0 4 ∧ z.2 ∈ Dcell
  rw [assemble]
  simp only [sourceCell,mem_setOf_eq,pt_height,pt,Fin.snoc_castSucc,Dcell,mem_pi,mem_univ,true_implies,mem_Ioo,mem_Ico]
  tauto

theorem source_fubini (f : Point → ℂ) (hf : Integrable f sourceMeasure) :
    IntegrableOn (fun s : ℝ => ((s⁻¹:ℝ):ℂ) * ∫ z in Dcell, f (pt z s)) (Ioo 0 4) ∧
    (∫ q, f q ∂sourceMeasure) = ∫ s in Ioo (0:ℝ) 4, ((s⁻¹:ℝ):ℂ) * ∫ z in Dcell, f (pt z s) := by
  let w (q : Point) := ENNReal.ofReal (q 3)⁻¹
  let g (q : Point) := ((q 3)⁻¹ : ℝ) • f q
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (measurable_pi_apply (3:Fin 4)).inv
  have hn : ∀ᵐ q ∂volume.restrict sourceCell, w q < ⊤ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun q => (w q).toReal • f q) =ᵐ[volume.restrict sourceCell] g := by
    filter_upwards [ae_restrict_mem Input3SourceBand.cell_meas] with q hq
    simp only [w,g,ENNReal.toReal_ofReal (inv_nonneg.mpr hq.2.1.le)]
  have hi := ((integrable_withDensity_iff_integrable_smul' hw hn).mp hf).congr he
  have hI : (∫ q, f q ∂sourceMeasure) = ∫ q in sourceCell, g q :=
    (integral_withDensity_eq_integral_toReal_smul hw hn f).trans (integral_congr_ae he)
  let ν := (volume.restrict (Ioo (0:ℝ) 4)).prod (volume.restrict Dcell)
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm
  have hp : Integrable (fun z : ℝ × Tangent => g (pt z.2 z.1)) ν := by
    have h := (hmp.integrableOn_comp_preimage E.measurableEmbedding).mpr hi
    rw [source_preimage] at h
    change Integrable (g ∘ E) (((volume : Measure ℝ).prod volume).restrict (Ioo 0 4 ×ˢ Dcell)) at h
    rw [← Measure.prod_restrict] at h
    simpa only [Function.comp_def,assemble] using h
  have hpI : ∫ q in sourceCell, g q = ∫ z : ℝ × Tangent, g (pt z.2 z.1) ∂ν := by
    rw [← hmp.setIntegral_preimage_emb E.measurableEmbedding g sourceCell,source_preimage]
    change (∫ z, g (E z) ∂((volume : Measure ℝ).prod volume).restrict (Ioo 0 4 ×ˢ Dcell)) = _
    rw [← Measure.prod_restrict]
    simp only [assemble,ν]
  have hcalc (s : ℝ) : (∫ z in Dcell, g (pt z s)) = ((s⁻¹:ℝ):ℂ) * ∫ z in Dcell, f (pt z s) := by
    simp only [g,pt_height,Complex.real_smul,smul_eq_mul,integral_const_mul]
  refine ⟨?_, ?_⟩
  · have h := hp.integral_prod_left
    simp only [hcalc] at h
    exact h
  · rw [hI,hpI,integral_prod _ hp]
    simp only [hcalc]

end Input3SourceModes
