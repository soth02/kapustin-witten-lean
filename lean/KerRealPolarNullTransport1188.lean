import KerRealCylinderPolarMass1163
import KerRealRestrictedPolar1163

/-!
Written C3 section 4 (kerreal-angularlift-1167-41c584 PROOF.md), in Lean:
(T1) spatialMeasure-null sets pull back to (volume × area)-null sets under the
exponential polar point `(s, p) ↦ fun i => exp s * p i` (the point inside
`KWCylinderObjects796.cylinder`), and (T2) its nested almost-everywhere corollary.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace KerRealPolarNullTransport1188
open KWKerRealSourceBindCore717

/-- The measurable hull of a spatial null set has Lebesgue-null upper part. -/
theorem hull_upper_null1188 (N : Set KWA3StaticSlices.SpatialPoint)
    (hN : KWA3SliceMeasure.spatialMeasure N = 0) :
    (volume : Measure KWA3StaticSlices.SpatialPoint)
      (toMeasurable KWA3SliceMeasure.spatialMeasure N ∩ KWA3SliceCore.spatialH) = 0 := by
  have h1 : KWA3SliceMeasure.spatialMeasure
      (toMeasurable KWA3SliceMeasure.spatialMeasure N) = 0 := by
    rw [measure_toMeasurable, hN]
  have h2 := Measure.restrict_apply (μ := (volume : Measure KWA3StaticSlices.SpatialPoint))
    (s := KWA3SliceCore.spatialH)
    (measurableSet_toMeasurable KWA3SliceMeasure.spatialMeasure N)
  rw [← h2]
  exact h1

/-- Height-truncated transport for a measurable set with null upper part. -/
theorem polar_null_from1188 (M : Set KWA3StaticSlices.SpatialPoint) (hM : MeasurableSet M)
    (hMH : (volume : Measure KWA3StaticSlices.SpatialPoint) (M ∩ KWA3SliceCore.spatialH) = 0)
    (z0 : ℝ) :
    (((volume : Measure ℝ).restrict (Ioi z0)).prod area)
      {q : ℝ × ↑Sphere |
        ((fun i => Real.exp q.1 * q.2.val i) : KWA3StaticSlices.SpatialPoint) ∈ M} = 0 := by
  have hMSm : MeasurableSet ((WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' M) :=
    hM.preimage (PiLp.volume_preserving_equiv (Fin 3)).measurable
  have hupper : (volume : Measure Space)
      ((WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' M ∩ {x : Space | 0 < x 2}) = 0 :=
    (PiLp.volume_preserving_equiv (Fin 3)).quasiMeasurePreserving.preimage_null hMH
  have hf : Measurable (((WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' M).indicator (1 : Space → ℝ≥0∞)) :=
    measurable_one.indicator hMSm
  have hF : Measurable (fun q : ℝ × ↑Sphere => ENNReal.ofReal (Real.exp q.1) *
      ((WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' M).indicator (1 : Space → ℝ≥0∞)
        (Real.exp q.1 • q.2.val)) := by
    apply Measurable.mul
    · exact (Real.measurable_exp.comp measurable_fst).ennreal_ofReal
    · exact hf.comp (by fun_prop : Continuous
        (fun q : ℝ × ↑Sphere => Real.exp q.1 • q.2.val)).measurable
  have hnull : ((volume : Measure Space).restrict {x : Space | 0 < x 2 ∧ Real.exp z0 < ‖x‖})
      ((WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' M) = 0 := by
    rw [Measure.restrict_apply hMSm]
    refine measure_mono_null ?_ hupper
    intro x hx
    exact ⟨hx.1, hx.2.1⟩
  have hae : ∀ᵐ x ∂((volume : Measure Space).restrict
      {x : Space | 0 < x 2 ∧ Real.exp z0 < ‖x‖}),
      ((WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' M).indicator (1 : Space → ℝ≥0∞) x /
        ENNReal.ofReal (‖x‖ ^ 2) = 0 := by
    filter_upwards [measure_zero_iff_ae_nmem.1 hnull] with x hx
    rw [indicator_of_not_mem hx, ENNReal.zero_div]
  have hint : ∫⁻ q, ENNReal.ofReal (Real.exp q.1) *
      ((WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' M).indicator (1 : Space → ℝ≥0∞)
        (Real.exp q.1 • q.2.val) ∂(((volume : Measure ℝ).restrict (Ioi z0)).prod area) = 0 := by
    rw [lintegral_prod_symm _ hF.aemeasurable]
    calc (∫⁻ p : ↑Sphere, ∫⁻ z in Ioi z0, ENNReal.ofReal (Real.exp z) *
          ((WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' M).indicator (1 : Space → ℝ≥0∞)
            (Real.exp z • p.val) ∂volume ∂area)
        = ∫⁻ p : ↑Sphere, ∫⁻ r in Ioi (Real.exp z0),
            ((WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' M).indicator (1 : Space → ℝ≥0∞)
              (r • p.val) ∂volume ∂area := by
          apply lintegral_congr
          intro p
          exact (KerRealCylinderPolarMass1163.lintegral_exp_substitution z0
            (fun r => ((WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' M).indicator (1 : Space → ℝ≥0∞)
              (r • p.val))).symm
      _ = ∫⁻ x in {x : Space | 0 < x 2 ∧ Real.exp z0 < ‖x‖},
            ((WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' M).indicator (1 : Space → ℝ≥0∞) x /
              ENNReal.ofReal (‖x‖ ^ 2) :=
          (KerRealCylinderPolarMass1163.upper_exterior_weighted_polar _ (Real.exp_pos z0) _ hf).symm
      _ = ∫⁻ _x in {x : Space | 0 < x 2 ∧ Real.exp z0 < ‖x‖}, (0 : ℝ≥0∞) :=
          lintegral_congr_ae hae
      _ = 0 := lintegral_zero
  have hFae := (lintegral_eq_zero_iff hF).1 hint
  rw [measure_zero_iff_ae_nmem]
  filter_upwards [hFae] with q hq
  intro hmem
  have hmem' : Real.exp q.1 • q.2.val ∈ (WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' M := hmem
  have hq' : ENNReal.ofReal (Real.exp q.1) *
      ((WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' M).indicator (1 : Space → ℝ≥0∞)
        (Real.exp q.1 • q.2.val) = 0 := hq
  rw [indicator_of_mem hmem', Pi.one_apply, mul_one] at hq'
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos q.1)).ne' hq'

/-- (T1) Written C3 Lemma T: polar null-set transport. -/
theorem polar_null_transport1188 (N : Set KWA3StaticSlices.SpatialPoint)
    (hN : KWA3SliceMeasure.spatialMeasure N = 0) :
    ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod KWKerRealSourceBindCore717.area)
      {q : ℝ × ↑KWKerRealSourceBindCore717.Sphere |
        ((fun i => Real.exp q.1 * q.2.val i) : KWA3StaticSlices.SpatialPoint) ∈ N} = 0 := by
  have hM : MeasurableSet (toMeasurable KWA3SliceMeasure.spatialMeasure N) :=
    measurableSet_toMeasurable _ _
  have hMH := hull_upper_null1188 N hN
  refine measure_mono_null (t := {q : ℝ × ↑Sphere |
      ((fun i => Real.exp q.1 * q.2.val i) : KWA3StaticSlices.SpatialPoint) ∈
        toMeasurable KWA3SliceMeasure.spatialMeasure N})
    (fun q hq => subset_toMeasurable _ _ hq) ?_
  have hcover : {q : ℝ × ↑Sphere |
      ((fun i => Real.exp q.1 * q.2.val i) : KWA3StaticSlices.SpatialPoint) ∈
        toMeasurable KWA3SliceMeasure.spatialMeasure N} ⊆
      ⋃ n : ℕ, ({q : ℝ × ↑Sphere |
        ((fun i => Real.exp q.1 * q.2.val i) : KWA3StaticSlices.SpatialPoint) ∈
          toMeasurable KWA3SliceMeasure.spatialMeasure N} ∩
        (Ioi (-(n : ℝ)) ×ˢ (univ : Set ↑Sphere))) := by
    intro q hq
    obtain ⟨n, hn⟩ := exists_nat_gt (-q.1)
    exact mem_iUnion.2 ⟨n, hq, show -(n : ℝ) < q.1 by linarith, mem_univ _⟩
  refine measure_mono_null hcover (measure_iUnion_null fun n => ?_)
  have h := polar_null_from1188 _ hM hMH (-(n : ℝ))
  have heq : ((volume : Measure ℝ).restrict (Ioi (-(n : ℝ)))).prod area =
      ((volume : Measure ℝ).prod area).restrict (Ioi (-(n : ℝ)) ×ˢ (univ : Set ↑Sphere)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [heq, Measure.restrict_apply' (measurableSet_Ioi.prod MeasurableSet.univ)] at h
  exact h

/-- (T2) Written C3 Corollary T': spatial a.e. properties hold for a.e. s > z0 and a.e. p. -/
theorem polar_ae_transport1188 (z0 : ℝ) (P : KWA3StaticSlices.SpatialPoint → Prop)
    (hP : ∀ᵐ z ∂KWA3SliceMeasure.spatialMeasure, P z) :
    ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioi z0)),
      ∀ᵐ p ∂KWKerRealSourceBindCore717.area,
        P ((fun i => Real.exp s * p.val i) : KWA3StaticSlices.SpatialPoint) := by
  have hprod : ∀ᵐ q ∂((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod
      KWKerRealSourceBindCore717.area),
      P ((fun i => Real.exp q.1 * q.2.val i) : KWA3StaticSlices.SpatialPoint) :=
    polar_null_transport1188 {z | ¬ P z} hP
  exact ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hprod)

end KerRealPolarNullTransport1188
