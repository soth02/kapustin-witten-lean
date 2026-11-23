import A3ActualAllBoundary

noncomputable section
namespace KWA3DirectGood
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWTargetBoundary KWRegularityImports KWA3PhysicalWeakField
open KWA3OrdinaryTraceRate KWA3ActualAllBoundary MeasureTheory

/-- Assemble the original minimum-target predicate on the same supplied field.
The carrier estimate supplies its quantitative bound, and the realization
supplies both literal core clauses. No regularity or uniqueness is inferred. -/
theorem good_of_same_representative (d : Data) (s : Amplitude) (nu E : ℝ)
    (hnu : 0 ≤ nu) (X : EnergyCarrier nu) (v : Correction)
    (hreal : SmoothRealization d nu s X v)
    (hX : ‖X‖ ≤ E * amplitudeSize s)
    (hg : GaugeOn d s v) (he : EquationsOn d s v)
    (hO1 : O1 d s (addCorrection (approximation d s) v))
    (hO2 : O2 d s (addCorrection (approximation d s) v))
    (hK1 : K1 d s (addCorrection (approximation d s) v))
    (hH1 : H1 d s (addCorrection (approximation d s) v))
    (hE1 : E1 d (addCorrection (approximation d s) v)) :
    Good d nu ((2 + nu) * E) s v := by
  rcases hreal with ⟨hv, _, hc, hwc, henergy⟩
  refine ⟨hv, hc, hwc, henergy.trans ?_, hg, he, hO1, hO2, hK1, hH1, hE1⟩
  apply ENNReal.ofReal_le_ofReal
  calc
    (2 + nu) * ‖X.val‖ ≤ (2 + nu) * (E * amplitudeSize s) :=
      mul_le_mul_of_nonneg_left hX (by linarith)
    _ = ((2 + nu) * E) * amplitudeSize s := by ring

/-- The one small radius is selected before the exponent, carrier, bound and
representative. The actual bent monodromy supplies H1, and the ordinary
half-power trace supplies O2, without a REG_bd premise. -/
theorem small_actual_good_of_same_representative (d : Data) (hd : ValidData d)
    (hI : KWTargetScalarImport.I0 d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ nu E : ℝ, 0 ≤ nu → 0 ≤ E →
      ∀ X : EnergyCarrier nu, ∀ v : Correction,
      SmoothRealization d nu s X v →
      correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) →
      ‖X‖ ≤ E * amplitudeSize s →
      GaugeOn d s v → EquationsOn d s v →
      O1 d s (addCorrection (approximation d s) v) →
      K1 d s (addCorrection (approximation d s) v) →
      E1 d (addCorrection (approximation d s) v) →
      OrdinaryHalfPowerControl d s v →
      0 ≤ (2 + nu) * E ∧ Good d nu ((2 + nu) * E) s v := by
  obtain ⟨rho, hrho, hfilters⟩ := small_actual_same_representative_all_filters d hd hI
  refine ⟨rho, hrho, ?_⟩
  intro s hs nu E hnu hE X v hreal hae hX hg he hO1 hK1 hE1 hrate
  obtain ⟨hr, _, hga, heq, ho, ho2, hk, hh, hend⟩ :=
    hfilters s hs nu X v hreal hae hg he hO1 hK1 hE1 hrate
  exact ⟨mul_nonneg (by linarith) hE,
    good_of_same_representative d s nu E hnu X v hr hX hga heq ho ho2 hk hh hend⟩

end KWA3DirectGood
