import JPIOutputContinuity
import JPIIntegrability
set_option autoImplicit false
open scoped BigOperators ContDiff
open KWCPhys363
namespace CPhysOriginalMixedDensityProductIntegrability183

theorem original_mixed_densities_product_integrable
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    let g : ℝ → P := fun t => prof v n t;
    let d : ℝ → P := fun t (H : Height) => radialDeriv v n t (H : ℝ);
    let w : ℝ → ℝ → C24 := fun t h => extend (g t) h;
    let dw : ℝ → ℝ → C24 := fun t h => radialDeriv v n t h;
    let z : ℝ → ℝ → C24 := fun t h => Tn n (g t) h - (1 / 2 : ℂ) • w t h;
    let dz : ℝ → ℝ → C24 := fun t h => Tn n (d t) h - (1 / 2 : ℂ) • dw t h;
    let A : ℝ → ℝ → ℝ := fun t h => (∑ i : Fin 24, star (dw t h i) * z t h i).re;
    let B : ℝ → ℝ → ℝ := fun t h => (∑ i : Fin 24, star (w t h i) * dz t h i).re;
    let μ : MeasureTheory.Measure (ℝ × ℝ) :=
      (MeasureTheory.volume : MeasureTheory.Measure ℝ).prod
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1));
    MeasureTheory.Integrable (fun th : ℝ × ℝ => A th.1 th.2) μ ∧
      MeasureTheory.Integrable (fun th : ℝ × ℝ => B th.1 th.2) μ := by
  intro g d w dw z dz A B μ
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (0 : ℝ) 1
  obtain ⟨hw, hdw, hhg, hhd, hag, had⟩ := JPIContinuity.original_joint_values_and_jets v hv n
  have hextd : ContinuousOn (fun th : ℝ × ℝ => extend (d th.1) th.2) S := by
    apply hdw.congr
    intro th _hth
    exact CPhysOriginalSpecifiedCartesianDerivatives183.extend_original_radialDeriv v n th.1 th.2
  have hTg := JPIOutputContinuity.output_continuousOn n g hw hhg hag
  have hTd := JPIOutputContinuity.output_continuousOn n d hextd hhd had
  have hz : ContinuousOn (fun th : ℝ × ℝ => z th.1 th.2) S :=
    hTg.sub (continuousOn_const.smul hw)
  have hdz : ContinuousOn (fun th : ℝ × ℝ => dz th.1 th.2) S :=
    hTd.sub (continuousOn_const.smul hdw)
  have hA : ContinuousOn (fun th : ℝ × ℝ => A th.1 th.2) S :=
    JPIOutputContinuity.pairing_continuousOn S _ _ hdw hz
  have hB : ContinuousOn (fun th : ℝ × ℝ => B th.1 th.2) S :=
    JPIOutputContinuity.pairing_continuousOn S _ _ hw hdz
  obtain ⟨lo, hi, C, _hlo, _hC, hb⟩ :=
    CPhysOriginalMixedDensityMajorant183.original_common_mixed_density_majorant v hv n
  constructor
  · exact JPIIntegrability.integrable_of_strip_bound _ lo hi C hA
      (fun t h hh => (hb t h hh).1)
      (fun t h hh ht => ((hb t h hh).2.2 ht).1)
  · exact JPIIntegrability.integrable_of_strip_bound _ lo hi C hB
      (fun t h hh => (hb t h hh).2.1)
      (fun t h hh ht => ((hb t h hh).2.2 ht).2)

end CPhysOriginalMixedDensityProductIntegrability183
