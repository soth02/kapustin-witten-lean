import PositiveHeightSource
import PositiveHeightIntegral

/-! The positive-height interpolation region of the literal 021 approximation.
The pointwise source premise of the integration lemma is discharged here.
All constants precede the amplitudes. This is not a global source estimate. -/
noncomputable section
namespace KWPositiveHeightBand
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetSource
open KWTargetEnergy KWPositiveHeightIntegral MeasureTheory Set
open scoped ENNReal

/-- The actual weighted source density on the compact interpolation band has a
quadratic amplitude bound, using only valid data, scalar smoothness and its PDE. -/
theorem small_bend_band_integral (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) (hS1 : S1 d) (nu : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧
      ∀ s : Amplitude, amplitudeSize s < rho →
        (∫⁻ p in bandRegion d,
          ENNReal.ofReal (sourceDensity (weightedSource nu (approximationSource d s)) p))
          ≤ ENNReal.ofReal (C * (amplitudeSize s)^2) := by
  have hhalf : bandRegion d ⊆ halfSpace := by
    intro p hp
    exact lt_of_lt_of_le hd.2.2.2.2.1 hp.2.1
  obtain ⟨K,hK,rho,hrho,hpoint⟩ := KWPositiveHeightSource.compact_source_bound
    d hd hs hS1 (bandRegion d) (band_compact d hd) hhalf
  obtain ⟨C,hC,hint⟩ := band_integral_bound d hd nu K hK
  exact ⟨C,hC,rho,hrho,fun s hsmall => hint s (hpoint s hsmall)⟩

/-- Existing exact spatial and height support identifies the entire upper
region with the compact interpolation band, including the endpoint heights. -/
theorem upper_integral_eq_band (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) (hS1 : S1 d) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) :
    (∫⁻ p in {p : Point | d.Y ≤ p 3},
      ENNReal.ofReal (sourceDensity (weightedSource nu (approximationSource d s)) p)) =
    (∫⁻ p in bandRegion d,
      ENNReal.ofReal (sourceDensity (weightedSource nu (approximationSource d s)) p)) := by
  have hm : MeasurableSet {p : Point | d.Y ≤ p 3} :=
    (isClosed_le continuous_const (continuous_apply 3)).measurableSet
  rw [←lintegral_indicator hm, ←lintegral_indicator (band_compact d hd).measurableSet]
  apply lintegral_congr
  intro p
  by_cases hlow : d.Y ≤ p 3
  · by_cases hwin : boundaryPoint p ∈ KWTargetBentSupport.window d
    · by_cases hhigh : p 3 ≤ 2*d.Y
      · simp [bandRegion,hlow,hwin,hhigh]
      · have hz := KWTargetApproximationSupport.source_high_zero d hd hs hS1 s p
          (lt_of_not_ge hhigh)
        simp [bandRegion,hlow,hwin,hhigh,sourceDensity,weightedSource,hz]
    · have hz := KWTargetApproximationSpatialSupport.source_outside_zero d hd hs hS1
        s hg p (lt_of_lt_of_le hd.2.2.2.2.1 hlow) hwin
      simp [bandRegion,hlow,hwin,sourceDensity,weightedSource,hz]
  · simp [bandRegion,hlow]

/-- Actual residual bound on all heights y ≥ Y. No pointwise source estimate,
scalar collar estimate, or singular inverse is an input. The weight exponent
is fixed before the constants; this does not claim uniformity as Y tends to zero. -/
theorem small_bend_upper_integral (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) (hS1 : S1 d) (nu : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧
      ∀ s : Amplitude, amplitudeSize s < rho →
        (∫⁻ p in {p : Point | d.Y ≤ p 3},
          ENNReal.ofReal (sourceDensity (weightedSource nu (approximationSource d s)) p))
          ≤ ENNReal.ofReal (C * (amplitudeSize s)^2) := by
  obtain ⟨C,hC,rho,hrho,hbound⟩ := small_bend_band_integral d hd hs hS1 nu
  obtain ⟨r,hr,hgeo⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨C,hC,min rho r,lt_min hrho hr,?_⟩
  intro s hsmall
  rw [upper_integral_eq_band d hd hs hS1 s (hgeo s (lt_of_lt_of_le hsmall (min_le_right _ _))).1 nu]
  exact hbound s (lt_of_lt_of_le hsmall (min_le_left _ _))

end KWPositiveHeightBand
