import KerRealOriginalCylinderExecution1161
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace KerRealCylinderPolarMass1163
open KWKerRealSourceBindCore717

/-- Exact three-dimensional round-area normalization, for nonnegative integrands. -/
theorem polar_lintegral (f : Space → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x) =
      ∫⁻ p : Sphere, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ 2) * f (r • p.val) ∂volume ∂roundArea := by
  have hdim : Module.finrank ℝ Space - 1 = 2 := by
    simp [Space, finrank_euclideanSpace]
  have hmp := (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hmp
  have htransport := hmp.lintegral_comp_emb
    (homeomorphUnitSphereProd Space).measurableEmbedding
    (fun q => f (((homeomorphUnitSphereProd Space).symm q).val))
  simp only [Homeomorph.symm_apply_apply] at htransport
  calc
    (∫⁻ x, f x) = ∫⁻ x : ({0}ᶜ : Set Space), f x.val ∂(volume.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl,
        restrict_compl_singleton]
    _ = ∫⁻ q : Sphere × Ioi (0 : ℝ), f (q.2.val • q.1.val)
        ∂roundArea.prod (Measure.volumeIoiPow 2) := by
      simpa only [homeomorphUnitSphereProd_symm_apply_coe] using htransport
    _ = ∫⁻ p : Sphere, ∫⁻ r : Ioi (0 : ℝ), f (r.val • p.val)
        ∂Measure.volumeIoiPow 2 ∂roundArea := by
      apply lintegral_prod
      exact (hf.comp (by fun_prop)).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro p
      have hfr : Measurable (fun r : Ioi (0 : ℝ) => f (r.val • p.val)) :=
        hf.comp (by fun_prop)
      rw [Measure.volumeIoiPow,
        lintegral_withDensity_eq_lintegral_mul _
          (measurable_subtype_coe.pow_const 2).ennreal_ofReal
          hfr]
      exact lintegral_subtype_comap measurableSet_Ioi
        (fun r => ENNReal.ofReal (r ^ 2) * f (r • p.val))

end KerRealCylinderPolarMass1163
