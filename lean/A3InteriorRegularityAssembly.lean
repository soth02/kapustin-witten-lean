import A3LocalSmoothGluing
import A3SameCarrierRealization
import A3UniversalWeakRows
import A3SmoothPointwiseEquations

noncomputable section
namespace KWA3InteriorRegularityAssembly
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports KWMinimumTarget
open KWA3PhysicalWeakField KWA3EuclideanInteriorEntry KWA3LocalSmoothGluing
open KWA3SameCarrierRealization KWA3UniversalWeakRows MeasureTheory
open KWA3SmoothPointwiseEquations KWA3PhysicalWeakRows KWA3ApproximationSmooth

/-- The remaining analytic input, restricted to local interior smoothing.
Written source: POINTWISE_ENTRY_015 section4 and the literal021 application
in EUCLIDEAN_BOOTSTRAP_ENTRY_071. All entry clauses are explicit in EuclideanEntry.
The conclusion is only a local smooth representative of the SAME field. It
contains no global gluing, energy/core estimate, pointwise KW/gauge equation,
boundary assertion, inverse, or REG predicate. This is a hypothesis, not a
Lean proof of the classical elliptic, Sobolev or Morrey statements. -/
def LocalEllipticSmoothing (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0 ≤ nu) : Prop :=
  ∀ X : EnergyCarrier nu, EuclideanEntry d s nu hnu X →
    LocalSmoothRepresentatives (physicalField d s nu X)

/-- The local analytic input gives the literal global faithful realization,
using proved gluing and072 rather than assuming any of its energy clauses. -/
theorem smooth_realization_of_local_input (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (hnu : 0 ≤ nu)
    (hlocal : LocalEllipticSmoothing d s nu hnu)
    (X : EnergyCarrier nu) (hentry : EuclideanEntry d s nu hnu X) :
    ∃ v : Correction, SmoothRealization d nu s X v ∧
      correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) := by
  obtain ⟨v,hv,he⟩ := exists_smooth_representative _ (hlocal X hentry)
  exact ⟨v,physical_smooth_same_carrier d s hg nu hnu X v hv he,he⟩

/-- The original REG_int, with its universal043 weak-solution class, follows
from the remaining local analytic input. The radius is chosen before the
amplitude, the local smoothing hypothesis, and the candidate weak field.
No inverse, graph-domain identification or REG premise is used. -/
theorem small_reg_int_from_local_elliptic_input (d : Data) (hd : ValidData d)
    (beta nu : ℝ) (hI : KWPackagedScalarImport.I0 d beta)
    (hnu : 0 ≤ nu) (hb1 : 1 < beta) (hb2 : beta < 2) (hgap : 3/2+nu < beta) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      LocalEllipticSmoothing d s nu hnu → REG_int d nu s := by
  obtain ⟨re,hre,he⟩ := small_actual_weak_solution_euclidean_entry d hd beta nu hI hnu hb1 hb2 hgap
  obtain ⟨rw,hrw,hw⟩ := small_actual_weak_solution_physical_rows d hd beta nu hI hnu hb1 hb2 hgap
  obtain ⟨rg,hrg,hg⟩ := small_geometry_and_approximation_smooth d hd hI.base.smooth
  let rho := min re (min rw rg)
  refine ⟨rho,lt_min hre (lt_min hrw hrg),?_⟩
  intro s hs hlocal X hX
  have hse : amplitudeSize s < re := hs.trans_le (min_le_left _ _)
  have hsrest : amplitudeSize s < min rw rg := hs.trans_le (min_le_right _ _)
  have hsw := hsrest.trans_le (min_le_left _ _)
  obtain ⟨hgeom,hB⟩ := hg s (hsrest.trans_le (min_le_right _ _))
  obtain ⟨v,hreal,hrep⟩ := smooth_realization_of_local_input d s hgeom nu hnu
    hlocal X (he s hse X hX)
  have hrows : ∀ᵐ p ∂halfSpaceMeasure,
      physicalWeakRows (approximation d s) (physicalField d s nu X)
        (physicalWeakDerivative d s nu hnu X) p = 0 := by
    filter_upwards [(hw s hsw X hX).2] with p hp
    rw [physicalWeakRows_components]
    ext r k
    exact hp r k
  have hpoint := actual_smooth_pointwise d s hgeom nu hnu X v hB hreal.1 hrep hrows
  exact ⟨v,hreal,hpoint⟩

end KWA3InteriorRegularityAssembly
