import SmallBendGeometry
import BentOrdinaryBoundary
import ScalarBackgroundImport

/-! The exact ordinary connection limit for every sufficiently small bend.
This consumer uses the named scalar input only for its first ordinary gradient
bound; it asserts neither the bent equations nor the monodromy conclusion. -/
noncomputable section
namespace KWTargetSmallBendBoundary
open KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetScalarImport KWTargetOrdinaryRates KWTargetOrdinaryTrace

/-- Geometry and the actual O2 limit follow uniformly for small amplitudes.
The scalar input is explicit. The weaker ScalarData antecedent of the original
MinimumKWTarget is unchanged and is not identified with I0. -/
theorem small_bend_O2 (d : Data) (hd : ValidData d) (hI0 : I0 d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ValidGeometry d s ∧ O2 d s (approximation d s) := by
  obtain ⟨rho,hrho,hgeo⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨beta,hbeta,_hbeta2,hordinary⟩ := hI0.ordinary
  have htrace := (gradient_bound_implies_traces d beta hbeta hordinary).2
  have ho := (trace_iff_O2 d).mp htrace
  exact ⟨rho,hrho,fun s hs => ⟨(hgeo s hs).1,
    KWTargetBentOrdinaryBoundary.O2_of_static d hd s (hgeo s hs).1 ho⟩⟩

end KWTargetSmallBendBoundary
