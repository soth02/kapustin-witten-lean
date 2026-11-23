import A3EndWeakAssembly
import A3OrdinaryTraceRate

noncomputable section
namespace KWA3AllBoundaryAssembly
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWTargetBoundary KWRegularityImports KWA3PhysicalWeakField
open KWA3OrdinaryTraceRate KWA3OrdinaryTracePreservation MeasureTheory

/-- Extend a SUPPLIED same-carrier representative, such as the one produced
by 078's small_weak_leading_and_end. This theorem does not assume that a
better representative exists: the half-power estimate is demanded on this
exact v. The original energy/core clauses and AE identity are returned
unchanged. The ordinary half-power estimate and prescribed limiting monodromy
remain explicit premises; the parametrix application producing the estimate
is not proved here. No Good, inverse or uniqueness claim. -/
theorem small_same_representative_all_boundary_filters (d : Data) (hd : ValidData d)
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
      (∀ γ : OrdinaryLoop d, PrescribedMonodromy d s γ) →
      SmoothRealization d nu s X v ∧
      correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) ∧
      GaugeOn d s v ∧ EquationsOn d s v ∧
      O1 d s (addCorrection (approximation d s) v) ∧
      O2 d s (addCorrection (approximation d s) v) ∧
      K1 d s (addCorrection (approximation d s) v) ∧
      H1 d s (addCorrection (approximation d s) v) ∧
      E1 d (addCorrection (approximation d s) v) := by
  obtain ⟨rho,hrho,happ⟩ := KWTargetSmallBendBoundary.small_bend_O2 d hd hI
  refine ⟨rho,hrho,?_⟩
  intro s hs nu X v hreal he hgauge heq hO1 hK1 hE1 hrate hmono
  have hO2 := O2_of_half_power d s (approximation d s) v (happ s hs).2 hrate
  have hH1 := H1_of_O2_and_monodromy d s _ hO2 hmono
  exact ⟨hreal,he,hgauge,heq,hO1,hO2,hK1,hH1,hE1⟩

end KWA3AllBoundaryAssembly
