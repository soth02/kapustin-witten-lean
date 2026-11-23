import CPhysOriginalOutputIteratedNorm225
import CPhysOriginalOutputAngularParseval225
import CPhysOriginalCombinedOutputSquareSplit216
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped BigOperators ENNReal
namespace CPhysOriginalOutputRepresentation225

/-- Per-mode integrability supplies measurability only; no constants are summed. -/
theorem combined_square_integrable
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    Integrable (fun th : ℝ × ℝ => square
      (radialDeriv v n th.1 th.2 +
        (Tn n (prof v n th.1) th.2 -
          (1 / 2 : ℂ) • extend (prof v n th.1) th.2)))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod
    (volume.restrict (Set.Ioo (0 : ℝ) 1))
  let z : ℝ × ℝ → C24 := fun th =>
    Tn n (prof v n th.1) th.2 - (1 / 2 : ℂ) • extend (prof v n th.1) th.2
  let R : ℝ × ℝ → ℝ := fun th => square (radialDeriv v n th.1 th.2)
  let Q : ℝ × ℝ → ℝ := fun th => square (z th)
  let A : ℝ × ℝ → ℝ := fun th =>
    (∑ i : Fin 24, star (radialDeriv v n th.1 th.2 i) * z th i).re
  have hR : Integrable R μ :=
    (CPhysOriginalRadialProfileSquareIntegrable118.original_radial_and_profile_square_integrable
      v hv n).1
  have hQ : Integrable Q μ :=
    CPhysOriginalShiftedOutputSquareIntegrability216.original_shifted_output_square_product_integrable
      v hv n
  have hA : Integrable A μ :=
    (CPhysOriginalMixedDensityProductIntegrability183.original_mixed_densities_product_integrable
      v hv n).1
  have hS : Integrable (fun th => R th + Q th + 2 * A th) μ :=
    (hR.add hQ).add (hA.const_mul 2)
  have heq : (fun th : ℝ × ℝ => square (radialDeriv v n th.1 th.2 + z th)) =
      (fun th => R th + Q th + 2 * A th) := by
    funext th
    exact CPhysOriginalCombinedOutputSquareSplit216.square_add_pairing _ _
  change Integrable (fun th : ℝ × ℝ => square (radialDeriv v n th.1 th.2 + z th)) μ
  rw [heq]
  exact hS

/-- Tonelli exchanges the complete signed family on the actual product measure. -/
theorem all_signed_exchange
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) :
    (∫⁻ t : ℝ, ∫⁻ h : ℝ in Set.Ioo (0 : ℝ) 1,
      ∑' n : ℤ, ENNReal.ofReal (square
        (radialDeriv v n t h + (Tn n (prof v n t) h -
          (1 / 2 : ℂ) • extend (prof v n t) h)))) =
      ∑' n : ℤ, ∫⁻ t : ℝ, ∫⁻ h : ℝ in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (square
          (radialDeriv v n t h + (Tn n (prof v n t) h -
            (1 / 2 : ℂ) • extend (prof v n t) h))) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod
    (volume.restrict (Set.Ioo (0 : ℝ) 1))
  let f : ℤ → ℝ × ℝ → ℝ≥0∞ := fun n th => ENNReal.ofReal (square
    (radialDeriv v n th.1 th.2 + (Tn n (prof v n th.1) th.2 -
      (1 / 2 : ℂ) • extend (prof v n th.1) th.2)))
  have hf (n : ℤ) : AEMeasurable (f n) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (combined_square_integrable v hv n).aestronglyMeasurable.aemeasurable
  have hsum : AEMeasurable (fun th => ∑' n : ℤ, f n th) μ :=
    AEMeasurable.ennreal_tsum hf
  calc
    _ = ∫⁻ th, ∑' n : ℤ, f n th ∂μ := (lintegral_prod _ hsum).symm
    _ = ∑' n : ℤ, ∫⁻ th, f n th ∂μ := lintegral_tsum hf
    _ = _ := tsum_congr fun n => lintegral_prod _ (hf n)

theorem original_output_representation
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v)
    (hm2 : MemLp (KWEnergyStepC3H2Model315.H2 v) 2
      KWA3SliceMeasure.spatialMeasure) :
    ENNReal.ofReal (‖hm2.toLp (KWEnergyStepC3H2Model315.H2 v)‖ ^ 2) =
      ∑' n : ℤ, ∫⁻ t : ℝ, (Rad v n t + Bn n (prof v n t)) := by
  rw [CPhysOriginalOutputIteratedNorm225.original_output_norm_iterated v hv hm2]
  calc
    _ = ∫⁻ t : ℝ, ∫⁻ h : ℝ in Set.Ioo (0 : ℝ) 1,
        ∑' n : ℤ, ENNReal.ofReal (square
          (radialDeriv v n t h + (Tn n (prof v n t) h -
            (1 / 2 : ℂ) • extend (prof v n t) h))) := by
      refine lintegral_congr fun t => lintegral_congr_ae ?_
      refine (ae_restrict_iff' measurableSet_Ioo).2
        (Filter.Eventually.of_forall fun h hh => ?_)
      exact CPhysOriginalOutputAngularParseval225.original_output_angular_parseval
        v hv t ⟨h, hh.1, hh.2.le⟩ hh.2
    _ = ∑' n : ℤ, ∫⁻ t : ℝ, ∫⁻ h : ℝ in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (square
          (radialDeriv v n t h + (Tn n (prof v n t) h -
            (1 / 2 : ℂ) • extend (prof v n t) h))) := all_signed_exchange v hv
    _ = _ := tsum_congr fun n =>
      CPhysOriginalCombinedOutputSquareSplit216.original_combined_output_square_split v hv n
end CPhysOriginalOutputRepresentation225
