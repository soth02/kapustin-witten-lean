import ActualContinuousRepresentative
import ContinuousRepresentativePatch

noncomputable section
set_option autoImplicit false
namespace KWActualContinuousRepresentative
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3EuclideanInteriorEntry
open KWContinuousRepresentativePatch MeasureTheory Set Filter

/-- One continuous representative on the entire open half-space, for the
same original weak field. Countable patching identifies local potentials
without changing the field's almost-everywhere class or its hypotheses.
This supplies continuity, not differentiability or the smoothing supplier. -/
theorem actual_global_continuous_representative
    (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (he : EuclideanEntry d s nu hnu X) :
    ∃ v : Correction, ContinuousOn (correctionValue v) halfSpace ∧
      correctionValue (physicalField d s nu X) =ᵐ[halfSpaceMeasure] correctionValue v := by
  obtain ⟨u, hu, hae⟩ := exists_continuousOn_representative halfSpace
    (correctionValue (physicalField d s nu X)) (by
      intro p hp
      obtain ⟨W, hWo, hWp, hWH, v, hv, heq⟩ :=
        actual_local_continuous_representative d s hg nu hnu X he p hp
      exact ⟨W, hWo, hWp, hWH, correctionValue v, hv, heq⟩)
  refine ⟨(fun x => (u x).1, fun x => (u x).2), ?_, ?_⟩
  · exact hu
  · exact hae

end KWActualContinuousRepresentative
