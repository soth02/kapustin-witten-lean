import A3SameCorrectionHolder
import A3EndWeakAssembly

noncomputable section
namespace KWA3WeakHolderEntry
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWTargetEnergy KWMinimumTarget
open KWRegularityImports KWAlignedAugmentedSource KWA3InteriorRegularityAssembly
open KWA3QuantitativeLocalC0 KWA3PhysicalWeakField KWA3EndStaticCoefficient
open KWA3EndWeakAssembly KWA3LinearHolder KWA3SameCorrectionHolder
open KWA3HolderSpace KWA3InitialHolderData KWA3RotationPhysical KWA3GaugeActualFirstJets
open MeasureTheory Set

/-- One original weak solution, one faithful smooth representative, and all
previous O1/K1/E1 conclusions together with actual initial ordinary Holder
entry. No initial Holder, normalized boundary estimate, or separate choice
of smooth representative is an input. All classical imports remain visible. -/
theorem small_weak_initial_holder (d : Data) (hd : ValidData d)
    (beta nu : ℝ) (hI : KWPackagedScalarImport.I0 d beta)
    (hnu : 0<nu) (hb1 : 1<beta) (hb2 : beta<2) (hgap : 3/2+nu<beta)
    (E : ℝ) (hE : 0≤E) (hC0 : ClassicalLocalC0)
    (hgradient : ScaledScalarGradient d) (hlinear : ClassicalLinearHolder) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      LocalEllipticSmoothing d s nu hnu.le →
      ∀X : EnergyCarrier nu,WeakSolution d nu s X → ‖X‖≤E*amplitudeSize s →
      ∃v : Correction,SmoothRealization d nu s X v ∧
        correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) ∧
        GaugeOn d s v ∧ EquationsOn d s v ∧
        O1 d s (addCorrection (approximation d s) v) ∧
        K1 d s (addCorrection (approximation d s) v) ∧
        E1 d (addCorrection (approximation d s) v) ∧
        (∀K : Set BoundaryPoint,IsCompact K → Convex ℝ K → K⊆physicalOrdinary d s →
          ∃eta : ℝ,0<eta ∧ eta≤1 ∧
            WeightedHolderOn (heightWindow K eta) (nu-1) (1/3) (correctionValue v) ∧
            WeightedHolderOn (heightWindow K eta) (nu-1) (1/3)
              (correctionValue (normalizeCorrection d s v))) := by
  have hnu1 : nu≤1 := by linarith
  obtain ⟨rw,hrw,hweak⟩ := small_weak_leading_and_end d hd beta nu hI hnu hb1 hb2
    hgap E hE hC0 hgradient
  obtain ⟨rh,hrh,hholder⟩ := small_same_correction_normalized_holder d hd beta hI hb1 hb2
    nu hnu hnu1 E hE hC0 hlinear
  refine ⟨min rw rh,lt_min hrw hrh,?_⟩
  intro s hs hsmooth X hweakX hnorm
  obtain ⟨v,hreal,hrep,hgauge,heq,hO1,hK1,hE1⟩ :=
    hweak s (hs.trans_le (min_le_left _ _)) hsmooth X hweakX hnorm
  have hsolve : ∀p∈halfSpace,augmentedSource (approximation d s) v p=0 := by
    intro p hp
    exact (augmented_zero_iff _ v p).mpr ⟨heq p hp,hgauge p hp⟩
  exact ⟨v,hreal,hrep,hgauge,heq,hO1,hK1,hE1,
    hholder s (hs.trans_le (min_le_right _ _)) X hnorm v hreal.1 hrep hsolve⟩

end KWA3WeakHolderEntry
