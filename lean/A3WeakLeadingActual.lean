import A3WeakLeadingPreservation
import A3ApproximationOrdinary
import A3ApproximationKnotBoundary

noncomputable section
namespace KWA3WeakLeadingActual
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWTargetBoundary KWRegularityImports KWA3InteriorRegularityAssembly
open KWA3QuantitativeLocalC0 KWA3WeakLeadingPreservation KWA3PhysicalWeakField
open KWA3ApproximationOrdinary KWA3ApproximationKnotBoundary MeasureTheory

/-- Conditional leading-boundary assembly for the original weak-solution
class. Actual approximation theorems discharge O1/K1, and all conclusions
refer to the SAME faithful smooth representative and original energy carrier.
The two classical local hypotheses stay separate; no inverse or weak-solution
existence is claimed, and O2/H1/E1/uniqueness are not conclusions. -/
theorem small_actual_weak_leading_boundaries (d : Data) (hd : ValidData d)
    (beta nu : ℝ) (hI : KWPackagedScalarImport.I0 d beta)
    (hnu : 0 < nu) (hb1 : 1 < beta) (hb2 : beta < 2) (hgap : 3/2+nu < beta)
    (K : ℝ) (hK : 0 ≤ K) (hquantitative : ClassicalLocalC0) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      LocalEllipticSmoothing d s nu hnu.le →
      ∀ X : EnergyCarrier nu, WeakSolution d nu s X → ‖X‖ ≤ K*amplitudeSize s →
      ∃ v : Correction, SmoothRealization d nu s X v ∧
        correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) ∧
        GaugeOn d s v ∧ EquationsOn d s v ∧
        O1 d s (addCorrection (approximation d s) v) ∧
        K1 d s (addCorrection (approximation d s) v) := by
  obtain ⟨rw,hrw,hw⟩ := small_weak_leading_preservation d hd beta nu hI hnu hb1 hb2 hgap
    K hK hquantitative
  obtain ⟨rk,hrk,hk⟩ := small_actual_approximation_K1 d hd hI.base
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨min rw (min rk rg),lt_min hrw (lt_min hrk hrg),?_⟩
  intro s hs hsmoothing X hX hnorm
  have hsw := hs.trans_le (min_le_left _ _)
  have hsrest := hs.trans_le (min_le_right _ _)
  have hsk := hsrest.trans_le (min_le_left _ _)
  have hsg := hsrest.trans_le (min_le_right _ _)
  exact hw s hsw hsmoothing X hX hnorm
    (approximation_O1 d hd s (hg s hsg).1 hI.base) (hk s hsk)

end KWA3WeakLeadingActual
