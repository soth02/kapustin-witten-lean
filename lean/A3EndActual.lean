import A3EndLocalConsumer
import A3EndExteriorBalls
import A3EndStaticCoefficient
import A3EndTailBalls
import A3ApproximationSmooth

noncomputable section
namespace KWA3EndActual
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWTargetEnergy KWMinimumTarget KWRegularityImports
open KWAlignedAugmentedSource KWA3ConstantPrincipalRows KWA3EuclideanCoordinates
open KWA3HeightForcingLp KWA3QuantitativeLocalC0 KWA3PhysicalWeakField
open KWA3EndLocalConsumer KWA3EndExteriorSupport KWA3EndExteriorBalls
open KWA3EndStaticCoefficient KWA3EndTailBalls
open MeasureTheory Set Filter

/-- Actual E1 for a smooth solved representative of an original carrier.
No amplitude bound on that carrier is needed for this end condition. Scalar
I0, its separately exposed global scaled-gradient estimate, and the SAME
classical local C0 theorem remain named analytic inputs. -/
theorem small_actual_E1 (d : Data) (hd : ValidData d)
    (hI : KWTargetScalarImport.I0 d) (hgradient : ScaledScalarGradient d)
    (hlocal : ClassicalLocalC0) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ nu : ℝ, 0 ≤ nu → ∀ X : EnergyCarrier nu, ∀ v : Correction,
      SmoothCorrection v →
      correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) →
      GaugeOn d s v → EquationsOn d s v →
      E1 d (addCorrection (approximation d s) v) := by
  obtain ⟨rt,hrt,ht⟩ := small_actual_localL4_eventually_small d hd
  obtain ⟨rg,hrg,hg⟩ := KWA3ApproximationSmooth.small_geometry_and_approximation_smooth d hd hI.smooth
  obtain ⟨R,hR,hE⟩ := actual_exterior d hd hI
  obtain ⟨Rb,hRb,hEb⟩ := actual_exterior_height_balls d hd hI
  obtain ⟨M,hM,hMb⟩ := normalized_static_coefficient d hI.comparison hgradient
  refine ⟨min rt rg,lt_min hrt hrg,?_⟩
  intro s hs nu hnu X v hv he hgauge heq
  obtain ⟨hgeometry,hBsmooth⟩ := hg s (hs.trans_le (min_le_right _ _))
  obtain ⟨hmem,hsmall⟩ := ht s (hs.trans_le (min_le_left _ _)) nu hnu X v hv he
  have hrows : ∀ p ∈ halfSpace, augmentedSource (approximation d s) v p=0 := by
    intro p hp
    exact (augmented_zero_iff _ v p).mpr ⟨heq p hp,hgauge p hp⟩
  apply E1_of_exterior_local_data d (approximation d s) v hBsmooth hv hlocal hrows
    (fun _ _ => hmem.mono_measure Measure.restrict_le_self) hsmall (max R Rb) M hM
  · intro p hp hpR z hz
    have hq : p+p 3 • z ∈ euclideanBall p (p 3/4) := by
      rw [←KWA3CriticalGeometry.dilationTranslation_image p (p 3) hp]
      exact ⟨z,hz,rfl⟩
    rw [(hEb s hgeometry p hp (lt_of_le_of_lt (le_max_right _ _) hpR) _ hq).2.2.1]
    exact hMb p hp z hz
  · intro p hp hpR z hz
    have hq : p+p 3 • z ∈ euclideanBall p (p 3/4) := by
      rw [←KWA3CriticalGeometry.dilationTranslation_image p (p 3) hp]
      exact ⟨z,hz,rfl⟩
    exact (hEb s hgeometry p hp (lt_of_le_of_lt (le_max_right _ _) hpR) _ hq).2.2.2
  · intro p hp hpR
    exact (hE s hgeometry p hp (lt_of_le_of_lt (le_max_left _ _) hpR)).1

end KWA3EndActual
