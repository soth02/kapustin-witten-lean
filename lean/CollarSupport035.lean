/-
Packet 035: the per-core angular collar, extended from the sampled VALUE to the sampled
TANGENTIAL DERIVATIVE blocks.

Review 024 (`exists_delta_valueOutput_hardyPart_eq_zero`) gives, for each actual core field, one
`δ > 0` such that at every positive radius the sampled value vanishes on the cap `{u | u 2 < δ}`.
The integrability side conditions left open by the weighted pairing (`hI1 … hI4` of
`weighted_scalar_tangential_ibp_ae`) need the same statement for the DERIVATIVE blocks, because the
weight `1/h` is unbounded exactly on that cap.

The point is that the accepted separation gives more than the value: the sampled point is outside
the CLOSED support, whose complement is open, so the slot function vanishes on a whole neighbourhood
and its Fréchet derivative — hence every `angularDeriv` block — vanishes there too.  This module
proves that.  It does NOT by itself discharge `hI1 … hI4`: a bounded-weight argument on the collar
is still required.  Nothing downstream assumes it.
-/
import SingularInterface
import CoreHardySupport

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWSingular035C

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- **The sampled point of a small-height direction is outside the closed support.** -/
theorem exists_delta_polarR_nmem_tsupport {v : SliceCorrection} (hv : SliceCore v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r : ℝ}, 0 < r → ∀ u : sphere (0 : E3) 1, (u : E3) 2 < δ →
      polarR r u ∉ tsupport (sliceValue v) := by
  obtain ⟨c, d, δ, _, _, hδ, _, hb⟩ := core_support_separation v hv
  refine ⟨δ, hδ, fun {r} hr u hu hmem => ?_⟩
  have h := (hb _ hmem).2.2
  rw [rad_polarR hr, polarR_smul_apply, mul_comm] at h
  have hle : δ ≤ (u : E3) 2 := le_of_mul_le_mul_left h hr
  linarith

/-- Outside the closed support a slot function vanishes on a whole neighbourhood. -/
theorem slotFun_eventuallyEq_zero {v : SliceCorrection} {z : SpatialPoint}
    (hz : z ∉ tsupport (sliceValue v)) (s : Slot) :
    slotFun v s =ᶠ[nhds z] fun _ => (0 : ℝ) := by
  have hU : (tsupport (sliceValue v))ᶜ ∈ nhds z := (isClosed_closure.isOpen_compl).mem_nhds hz
  filter_upwards [hU] with y hy
  exact sliceCoefficient_eq_zero_of_nmem_tsupport hy s

/-- **Every tangential derivative block vanishes at a sampled point outside the closed support.** -/
theorem angularDeriv_eq_zero_of_nmem {v : SliceCorrection} {r : ℝ} {u : sphere (0 : E3) 1}
    (hz : polarR r u ∉ tsupport (sliceValue v)) (s : Slot) (j : Fin 3) :
    angularDeriv (slotFun v s) u r j = 0 := by
  rw [angularDeriv, (slotFun_eventuallyEq_zero hz s).fderiv_eq]
  simp

/-- **The per-core collar for the value AND the derivative blocks.** -/
theorem exists_delta_slot_and_deriv_eq_zero {v : SliceCorrection} (hv : SliceCore v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r : ℝ}, 0 < r → ∀ u : sphere (0 : E3) 1, (u : E3) 2 < δ →
      (∀ s : Slot, slotFun v s (polarR r u) = 0) ∧
        ∀ (s : Slot) (j : Fin 3), angularDeriv (slotFun v s) u r j = 0 := by
  obtain ⟨δ, hδ, hcol⟩ := exists_delta_polarR_nmem_tsupport hv
  refine ⟨δ, hδ, fun {r} hr u hu => ⟨fun s => ?_, fun s j => ?_⟩⟩
  · exact sliceCoefficient_eq_zero_of_nmem_tsupport (hcol hr u hu) s
  · exact angularDeriv_eq_zero_of_nmem (hcol hr u hu) s j

end KWSingular035C
