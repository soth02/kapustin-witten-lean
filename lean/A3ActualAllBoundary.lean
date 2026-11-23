import A3AllBoundaryAssembly
import A4ActualGaugeConnection

noncomputable section
namespace KWA3ActualAllBoundary
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWTargetBoundary KWRegularityImports KWA3PhysicalWeakField
open KWA3OrdinaryTraceRate KWA3OrdinaryTracePreservation KWA3AllBoundaryAssembly
open KWA4ActualGauge MeasureTheory

/-- Actual approximation O2 and H1, including the fully constructed bent
limiting monodromy. ValidData and the base scalar import are the only inputs. -/
theorem small_actual_approximation_O2_H1 (d : Data) (hd : ValidData d)
    (hI : KWTargetScalarImport.I0 d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      O2 d s (approximation d s) ∧ H1 d s (approximation d s) := by
  obtain ⟨ro,hro,ho⟩ := KWTargetSmallBendBoundary.small_bend_O2 d hd hI
  obtain ⟨rm,hrm,hm⟩ := small_actual_prescribed_monodromy d hd
  refine ⟨min ro rm,lt_min hro hrm,?_⟩
  intro s hs
  have hO2 := (ho s (hs.trans_le (min_le_left _ _))).2
  exact ⟨hO2,H1_of_O2_and_monodromy d s _ hO2 (hm s (hs.trans_le (min_le_right _ _)))⟩

/-- Extend the SAME supplied078 representative using the actual bent
monodromy theorem. The ordinary half-power estimate on this exact v remains
explicit and is not inferred from the leading height-weighted decay. All
original energy/core clauses and the physical AE identity are preserved.
This is no existence, uniqueness, ordinary-parametrix, REG_bd or Good proof. -/
theorem small_actual_same_representative_all_filters (d : Data) (hd : ValidData d)
    (hI : KWTargetScalarImport.I0 d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ nu : ℝ, ∀ X : EnergyCarrier nu, ∀ v : Correction,
      SmoothRealization d nu s X v →
      correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) →
      GaugeOn d s v → EquationsOn d s v →
      O1 d s (addCorrection (approximation d s) v) →
      K1 d s (addCorrection (approximation d s) v) →
      E1 d (addCorrection (approximation d s) v) →
      OrdinaryHalfPowerControl d s v →
      SmoothRealization d nu s X v ∧
      correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) ∧
      GaugeOn d s v ∧ EquationsOn d s v ∧
      O1 d s (addCorrection (approximation d s) v) ∧
      O2 d s (addCorrection (approximation d s) v) ∧
      K1 d s (addCorrection (approximation d s) v) ∧
      H1 d s (addCorrection (approximation d s) v) ∧
      E1 d (addCorrection (approximation d s) v) := by
  obtain ⟨ra,hra,ha⟩ := small_same_representative_all_boundary_filters d hd hI
  obtain ⟨rm,hrm,hm⟩ := small_actual_prescribed_monodromy d hd
  refine ⟨min ra rm,lt_min hra hrm,?_⟩
  intro s hs nu X v hreal he hgauge heq hO1 hK1 hE1 hrate
  exact ha s (hs.trans_le (min_le_left _ _)) nu X v hreal he hgauge heq hO1 hK1 hE1
    hrate (hm s (hs.trans_le (min_le_right _ _)))

end KWA3ActualAllBoundary
