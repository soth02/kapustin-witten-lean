import Input3SourceFubini
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3SeparatedKernel Input3SourceModes
open private Input3SourceModes.E Input3SourceModes.assemble Input3SourceModes.source_preimage from Input3SourceFubini
set_option autoImplicit false
noncomputable section
namespace Input3SourceMajorant

/-- Converse disintegration for the original half-open source and its ds/s density. -/
theorem bound (f : Point → ℝ) (hf : Measurable f) (h0 : ∀ q, 0≤f q)
    (G : ℝ → ℝ) (hG : Integrable G) (hG0 : ∀ s, 0≤G s)
    (hs : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 4), IntegrableOn (fun z => f (pt z s)) Dcell ∧
      s⁻¹*(∫ z in Dcell, f (pt z s))≤G s) :
    Integrable f sourceMeasure ∧ (∫ q, f q ∂sourceMeasure)≤∫ s, G s := by
  let w (q : Point) := ENNReal.ofReal (q 3)⁻¹
  let g (q : Point) := (q 3)⁻¹*f q
  let μ := volume.restrict (Ioo (0:ℝ) 4)
  let ν := volume.restrict Dcell
  have hme : Measurable (fun z : ℝ × Tangent => g (pt z.2 z.1)) := by
    dsimp only [g]; simp only [pt_height]
    exact measurable_fst.inv.mul (hf.comp (by rw [show (fun z : ℝ × Tangent => pt z.2 z.1) = (Input3SourceModes.E : (ℝ × Tangent) → Point) by funext z; exact (Input3SourceModes.assemble z).symm]; exact Input3SourceModes.E.measurable))
  have hpos (s : ℝ) (hs : 0<s) (r : Tangent) : ‖g (pt r s)‖=s⁻¹*f (pt r s) := by
    simp only [g,pt_height,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hs.le) (h0 _))]
  let F (s : ℝ) := ∫ r, ‖g (pt r s)‖ ∂ν
  have hFme : AEStronglyMeasurable F μ := hme.norm.aestronglyMeasurable.integral_prod_right'
  have hFbound : ∀ᵐ s ∂μ, F s≤G s := by
    filter_upwards [hs,ae_restrict_mem (μ:=volume) measurableSet_Ioo] with s h hs4
    simpa only [F,ν,hpos s hs4.1,integral_const_mul] using h.2
  have hFI := hG.integrableOn.mono' hFme (hFbound.mono fun s h => by
    change ‖F s‖≤G s; rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact h)
  have hp : Integrable (fun z : ℝ × Tangent => g (pt z.2 z.1)) (μ.prod ν) :=
    (integrable_prod_iff hme.aestronglyMeasurable).2 ⟨hs.mono (fun s h => by simpa only [g,pt_height] using h.1.const_mul s⁻¹),hFI⟩
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm
  have hg : IntegrableOn g sourceCell := by
    apply (hmp.integrableOn_comp_preimage Input3SourceModes.E.measurableEmbedding).mp
    rw [Input3SourceModes.source_preimage]
    change Integrable (g ∘ Input3SourceModes.E) (((volume : Measure ℝ).prod volume).restrict (Ioo 0 4 ×ˢ Dcell))
    rw [←Measure.prod_restrict]; simpa only [Function.comp_def,Input3SourceModes.assemble] using hp
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (measurable_pi_apply (3:Fin 4)).inv
  have hn : ∀ᵐ q ∂volume.restrict sourceCell, w q < ⊤ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi : Integrable f sourceMeasure := by
    apply (integrable_withDensity_iff_integrable_smul' hw hn).2
    apply hg.congr
    filter_upwards [ae_restrict_mem Input3SourceBand.cell_meas] with q hq
    simp only [w,g,ENNReal.toReal_ofReal (inv_nonneg.mpr hq.2.1.le),smul_eq_mul]
  refine ⟨hi,?_⟩
  have hh := (source_fubini (fun q => (f q:ℂ)) hi.ofReal).2
  simp_rw [integral_complex_ofReal,←Complex.ofReal_mul] at hh
  rw [integral_complex_ofReal] at hh
  rw [Complex.ofReal_injective hh]
  have hEq : (fun s => s⁻¹*∫ r in Dcell, f (pt r s)) =ᵐ[μ] F := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with s hs4
    simp only [F,ν,hpos s hs4.1,integral_const_mul]
  apply (le_of_eq (integral_congr_ae hEq)).trans
  exact (integral_mono_ae hFI hG.integrableOn hFbound).trans
    (integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall hG0) hG)

end Input3SourceMajorant
