import A3InteriorRegularityAssembly
import A3BoundaryDecayAssembly

/-! Compose existing weak-row, same-carrier smoothing and leading-boundary
consumers. Both classical local analytic hypotheses remain visible and
separate. No weak solution, KW inverse or uniqueness is constructed here. -/
noncomputable section
namespace KWA3WeakLeadingPreservation
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWTargetBoundary KWRegularityImports KWA3InteriorRegularityAssembly
open KWA3UniversalWeakRows KWA3ApproximationSmooth KWA3SmoothPointwiseEquations
open KWA3PhysicalWeakField KWA3PhysicalWeakRows KWA3QuantitativeLocalC0
open KWA3BoundaryDecayAssembly MeasureTheory

/-- One radius gives one faithful smooth representative with all original
energy/core clauses, its explicit AE identity, the actual equations/gauge,
and preservation of the approximation's O1/K1. The weak solution and its
amplitude norm bound are hypotheses, not conclusions. -/
theorem small_weak_leading_preservation (d : Data) (hd : ValidData d)
    (beta nu : ℝ) (hI : KWPackagedScalarImport.I0 d beta)
    (hnu : 0 < nu) (hb1 : 1 < beta) (hb2 : beta < 2) (hgap : 3/2+nu < beta)
    (K : ℝ) (hK : 0 ≤ K) (hquantitative : ClassicalLocalC0) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      LocalEllipticSmoothing d s nu hnu.le →
      ∀ X : EnergyCarrier nu, WeakSolution d nu s X → ‖X‖ ≤ K*amplitudeSize s →
      O1 d s (approximation d s) → K1 d s (approximation d s) →
      ∃ v : Correction, SmoothRealization d nu s X v ∧
        correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) ∧
        GaugeOn d s v ∧ EquationsOn d s v ∧
        O1 d s (addCorrection (approximation d s) v) ∧
        K1 d s (addCorrection (approximation d s) v) := by
  obtain ⟨re,hre,hentry⟩ := small_actual_weak_solution_euclidean_entry d hd beta nu hI
    hnu.le hb1 hb2 hgap
  obtain ⟨rw,hrw,hweakrows⟩ := small_actual_weak_solution_physical_rows d hd beta nu hI
    hnu.le hb1 hb2 hgap
  obtain ⟨rg,hrg,hgeometry⟩ := small_geometry_and_approximation_smooth d hd hI.base.smooth
  obtain ⟨rp,hrp,hpreserve⟩ := small_actual_leading_boundary_preservation d hd beta hI
    hb1 hb2 nu hnu (by linarith) K hK hquantitative
  refine ⟨min re (min rw (min rg rp)),lt_min hre (lt_min hrw (lt_min hrg hrp)),?_⟩
  intro s hs hsmoothing X hX hnorm happO1 happK1
  have hse := hs.trans_le (min_le_left _ _)
  have hsrest := hs.trans_le (min_le_right _ _)
  have hsw := hsrest.trans_le (min_le_left _ _)
  have hsrest2 := hsrest.trans_le (min_le_right _ _)
  have hsg := hsrest2.trans_le (min_le_left _ _)
  have hsp := hsrest2.trans_le (min_le_right _ _)
  obtain ⟨hg,hB⟩ := hgeometry s hsg
  obtain ⟨v,hreal,hrep⟩ := smooth_realization_of_local_input d s hg nu hnu.le
    hsmoothing X (hentry s hse X hX)
  have hrows : physicalWeakRows (approximation d s) (physicalField d s nu X)
      (physicalWeakDerivative d s nu hnu.le X) =ᵐ[halfSpaceMeasure] 0 := by
    filter_upwards [(hweakrows s hsw X hX).2] with p hp
    rw [physicalWeakRows_components]
    ext r k
    exact hp r k
  have hpoint := actual_smooth_pointwise d s hg nu hnu.le X v hB hreal.1 hrep hrows
  have hleading := hpreserve s hsp X hnorm v hreal.1 hrep hpoint.1 hpoint.2
  exact ⟨v,hreal,hrep,hpoint.1,hpoint.2,hleading.1 happO1,hleading.2 happK1⟩

end KWA3WeakLeadingPreservation
