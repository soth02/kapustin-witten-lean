import A3WeakLeadingActual
import A3EndActual

noncomputable section
namespace KWA3EndWeakAssembly
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWTargetBoundary KWRegularityImports KWA3InteriorRegularityAssembly
open KWA3QuantitativeLocalC0 KWA3WeakLeadingActual KWA3PhysicalWeakField
open KWA3EndActual KWA3EndStaticCoefficient MeasureTheory

/-- One original weak solution has one faithful smooth representative with
all original carrier/core/energy clauses, the exact physical AE identity,
the pointwise equations and affine gauge, and O1/K1/E1. Qualitative local
smoothing, quantitative local C0 and the global scalar gradient bound are
separate explicit analytic inputs. This neither constructs a weak solution
nor asserts O2, H1, Good, an inverse, or uniqueness. -/
theorem small_weak_leading_and_end (d : Data) (hd : ValidData d)
    (beta nu : ℝ) (hI : KWPackagedScalarImport.I0 d beta)
    (hnu : 0 < nu) (hb1 : 1 < beta) (hb2 : beta < 2) (hgap : 3/2+nu < beta)
    (K : ℝ) (hK : 0 ≤ K) (hquantitative : ClassicalLocalC0)
    (hgradient : ScaledScalarGradient d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      LocalEllipticSmoothing d s nu hnu.le →
      ∀ X : EnergyCarrier nu, WeakSolution d nu s X → ‖X‖ ≤ K*amplitudeSize s →
      ∃ v : Correction, SmoothRealization d nu s X v ∧
        correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) ∧
        GaugeOn d s v ∧ EquationsOn d s v ∧
        O1 d s (addCorrection (approximation d s) v) ∧
        K1 d s (addCorrection (approximation d s) v) ∧
        E1 d (addCorrection (approximation d s) v) := by
  obtain ⟨rl,hrl,hl⟩ := small_actual_weak_leading_boundaries d hd beta nu hI hnu hb1 hb2
    hgap K hK hquantitative
  obtain ⟨re,hre,he⟩ := small_actual_E1 d hd hI.base hgradient hquantitative
  refine ⟨min rl re,lt_min hrl hre,?_⟩
  intro s hs hsmoothing X hX hnorm
  obtain ⟨v,hreal,hrep,hgauge,heq,hO1,hK1⟩ :=
    hl s (hs.trans_le (min_le_left _ _)) hsmoothing X hX hnorm
  exact ⟨v,hreal,hrep,hgauge,heq,hO1,hK1,
    he s (hs.trans_le (min_le_right _ _)) nu hnu.le X v hreal.1 hrep hgauge heq⟩

end KWA3EndWeakAssembly
