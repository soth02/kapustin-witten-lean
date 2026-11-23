import A3QuantitativeHeightEntry
import A3BoundaryDecayOrdinary
import A3BoundaryDecayKnot

noncomputable section
namespace KWA3BoundaryDecayAssembly
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget KWTargetBoundary KWRegularityImports
open KWA3QuantitativeLocalC0 KWA3QuantitativeHeightEntry KWA3PhysicalWeakField
open KWA3BoundaryDecayOrdinary KWA3BoundaryDecayKnot KWAlignedAugmentedSource MeasureTheory

/-- Exact leading-boundary preservation for the actual solved correction.
The local classical estimate, smooth same-carrier solution, carrier amplitude
bound, and approximation's O1/K1 remain visible. The single bend radius comes
before the bend, carrier, representative and ALL boundary windows. -/
theorem small_actual_leading_boundary_preservation (d : Data) (hd : ValidData d)
    (beta : ℝ) (hI : KWPackagedScalarImport.I0 d beta) (hb1 : 1 < beta) (hb2 : beta < 2)
    (nu : ℝ) (hnu : 0 < nu) (hnu1 : nu ≤ 1) (K : ℝ) (hK : 0 ≤ K)
    (hlocal : ClassicalLocalC0) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ X : EnergyCarrier nu, ‖X‖ ≤ K*amplitudeSize s →
      ∀ v : Correction, SmoothCorrection v →
      correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) →
      GaugeOn d s v → EquationsOn d s v →
        (O1 d s (approximation d s) → O1 d s (addCorrection (approximation d s) v)) ∧
        (K1 d s (approximation d s) → K1 d s (addCorrection (approximation d s) v)) := by
  obtain ⟨rh,hrh,hheight⟩ := small_actual_compact_height_control d hd beta hI hb1 hb2
    nu hnu hnu1 K hK hlocal
  obtain ⟨rg,hrg,hgeom⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨min rh rg,lt_min hrh hrg,?_⟩
  intro s hs X hX v hv he hg heq
  have hrows : ∀ p ∈ halfSpace, augmentedSource (approximation d s) v p=0 := by
    intro p hp
    exact (augmented_zero_iff _ v p).mpr ⟨heq p hp,hg p hp⟩
  have hc := hheight s (hs.trans_le (min_le_left _ _)) X hX v hv he hrows
  have hgeometry := (hgeom s (hs.trans_le (min_le_right _ _))).1
  exact ⟨O1_add_of_control d hd s hgeometry _ v nu hnu hc,
    K1_add_of_control d hd s _ v nu hnu hc⟩

end KWA3BoundaryDecayAssembly
