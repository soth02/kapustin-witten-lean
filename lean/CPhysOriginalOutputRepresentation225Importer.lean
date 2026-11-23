import CPhysOriginalOutputRepresentation225
import CPhysOriginalOutputIteratedNorm225
import CPhysOriginalOutputAngularParseval225
import CPhysOriginalCombinedOutputSquareSplit216
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped BigOperators ENNReal
namespace CPhysOriginalOutputRepresentation225Importer

theorem arbitrary_original_output_representation
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v)
    (hm2 : MemLp (KWEnergyStepC3H2Model315.H2 v) 2
      KWA3SliceMeasure.spatialMeasure) :
    ENNReal.ofReal (‖hm2.toLp (KWEnergyStepC3H2Model315.H2 v)‖ ^ 2) =
      ∑' n : ℤ, ∫⁻ t : ℝ, (Rad v n t + Bn n (prof v n t)) := by
  exact CPhysOriginalOutputRepresentation225.original_output_representation v hv hm2

/-- The literal second clause of RepId at the physical carrier, with the SAME hm2. -/
theorem repId_output_clause
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v)
    (hm2 : MemLp (KWEnergyStepC3H2Model315.H2 v) 2
      KWA3SliceMeasure.spatialMeasure) :
    ENNReal.ofReal (‖hm2.toLp (KWEnergyStepC3H2Model315.H2 v)‖ ^ 2) =
      ∑' n : ℤ, ∫⁻ t : ℝ,
        (c_phys.Rad v n t + c_phys.Bn n (c_phys.prof v n t)) := by
  exact CPhysOriginalOutputRepresentation225.original_output_representation v hv hm2
end CPhysOriginalOutputRepresentation225Importer
