import WeightedAugmentedSource

/-! A new transparent scalar package. The frozen scalar import and target
antecedents are unchanged. Packaging is not a proof of either analytic input. -/
noncomputable section
namespace KWPackagedScalarImport
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget KWTargetEnergy
open KWTargetSource KWTargetScalarResidualInput KWAlignedAugmentedSource
open KWWeightedAugmentedSource MeasureTheory
open scoped ENNReal

structure I0 (d:Data) (beta:ℝ) : Prop where
  base : KWTargetScalarImport.I0 d
  secondOrder : ThinScalarJets d beta

theorem package_iff (d:Data) (beta:ℝ) :
    I0 d beta ↔ KWTargetScalarImport.I0 d ∧ ThinScalarJets d beta :=
  ⟨fun h=>⟨h.base,h.secondOrder⟩,fun h=>⟨h.1,h.2⟩⟩

/-- Exact041 physical source consumer, with every exponent condition retained. -/
theorem global_source_bound (d:Data) (hd:ValidData d) (beta nu:ℝ) (h:I0 d beta)
    (hnu:0≤nu) (hb1:1<beta) (hb2:beta<2) (hgap:3/2+nu<beta) :
    ∃K:ℝ,0≤K ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho →
      (∫⁻p,ENNReal.ofReal (sourceDensity (weightedSource nu (approximationSource d s)) p)
        ∂halfSpaceMeasure)≤ENNReal.ofReal (K*(amplitudeSize s)^2) ∧
      (∫⁻p,ENNReal.ofReal (sourceDensity (weightedSource nu (approximationSource d s)) p)
        ∂halfSpaceMeasure)<⊤ :=
  KWActualGlobalSourceBound.global_weighted_source_bound d hd h.base nu beta hnu hb1 hb2 hgap h.secondOrder

/-- Exact042 physical augmented forcing consumer. It appends the zero gauge
row but does not assert an aligned integral estimate or an inverse. -/
theorem augmented_source_bound (d:Data) (hd:ValidData d) (beta nu:ℝ) (h:I0 d beta)
    (hnu:0≤nu) (hb1:1<beta) (hb2:beta<2) (hgap:3/2+nu<beta) :
    ∃K:ℝ,0≤K ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho →
      (∫⁻p,ENNReal.ofReal
        (KWAlignedAugmentedSource.density (weightedOutput nu (augmentedSource (approximation d s) 0) p))
        ∂halfSpaceMeasure)≤ENNReal.ofReal (K*(amplitudeSize s)^2) ∧
      (∫⁻p,ENNReal.ofReal
        (KWAlignedAugmentedSource.density (weightedOutput nu (augmentedSource (approximation d s) 0) p))
        ∂halfSpaceMeasure)<⊤ :=
  physical_augmented_global_bound d hd h.base nu beta hnu hb1 hb2 hgap h.secondOrder

end KWPackagedScalarImport