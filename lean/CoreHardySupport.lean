import CoreHardy

/-! # Packet 024: support away from the equator on the actual core (boundary-term clause)

The weighted spherical identity behind `HardyBound 4` has no equatorial boundary term because **each** core field vanishes
identically on a low-height cap `{u | u 2 < δ}` of its own `δ > 0` (accepted `core_support_separation`, opus-008-completion),
not because all fields share one cutoff.  This module records that fact on the actual `valueOutput` and the actual Hardy slot
block `hardyPart (angularOutput v r u)` at every positive sampling radius.  It is the hypothesis a future integration by parts
consumes; it is not itself an integration by parts. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWReverseCore

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWAngularCoreUnique KWCRadialInterface KWCRadialQuadratic KWCRadialEstimate
open KWAngularCoreSymmetry KWAngularCoreEnergy
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- Outside the closed support of the slice value, every slot coefficient vanishes. -/
theorem sliceCoefficient_eq_zero_of_nmem_tsupport {v : SliceCorrection} {z : SpatialPoint}
    (hz : z ∉ tsupport (sliceValue v)) (s : Slot) : sliceCoefficient v z s = 0 := by
  have h0 : sliceValue v z = 0 := image_eq_zero_of_nmem_tsupport hz
  have h1 : v.1 z = 0 := by simpa [sliceValue] using congrArg Prod.fst h0
  have h2 : v.2 z = 0 := by simpa [sliceValue] using congrArg Prod.snd h0
  simp only [sliceCoefficient]
  split
  · simp [h1]
  · simp [h2]

/-- **Support away from the equator on the actual core.**  For every core field there is `δ > 0` such that, at every positive
sampling radius, the value output and the Hardy slot block vanish on the cap `{u | u 2 < δ}`. -/
theorem exists_delta_valueOutput_hardyPart_eq_zero {v : SliceCorrection} (hv : SliceCore v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r : ℝ}, 0 < r → ∀ u : sphere (0 : E3) 1, (u : E3) 2 < δ →
      valueOutput v r u = 0 ∧ hardyPart (angularOutput v r u) = 0 := by
  obtain ⟨c, d, δ, _, _, hδ, _, hb⟩ := core_support_separation v hv
  refine ⟨δ, hδ, fun {r} hr u hu => ?_⟩
  have hnot : polarR r u ∉ tsupport (sliceValue v) := by
    intro hmem
    have h := (hb _ hmem).2.2
    rw [rad_polarR hr, polarR_smul_apply, mul_comm] at h
    have : δ ≤ (u : E3) 2 := le_of_mul_le_mul_left h hr
    linarith
  have hval : valueOutput v r u = 0 := by
    ext s
    simp only [valueOutput_apply, PiLp.zero_apply]
    exact sliceCoefficient_eq_zero_of_nmem_tsupport hnot s
  exact ⟨hval, by rw [KWAngularOperator.hardyPart_angularOutput_eq, hval, smul_zero]⟩

end KWReverseCore

#print axioms KWReverseCore.exists_delta_valueOutput_hardyPart_eq_zero
