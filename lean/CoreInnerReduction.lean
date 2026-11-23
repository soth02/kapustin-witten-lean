import OperatorEnergyOriginal

/-! # Packet 016: checked reduction of the core pairing (parent integration of helper A's probe)

The core inner product `⟪J (corePoint hv hr), B (corePoint hw hs)⟫_ℝ`, for independent core fields `v, w` and
independent radii `r, s > 0`, equals the explicit `σplus` integral of the frozen fiber formula `bFiber`.  This states
the exact obligation of `SymmetricPair J B` on the core in checked form; **no symmetry claim is made here**, and the
equality of the two reduced integrals (the actual core symmetry identity) remains unproved.  Source: helper A's
`agents/a/probes/CoreInnerReduction.lean`, copied by the parent with only this docstring and the namespace name changed. -/

set_option autoImplicit false

open MeasureTheory Set
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWAngularCarrier KWValueCarrier
open KWAngularClosedGraph KWAngularJointAdmission KWCConeTransport KWCConeEnergy KWAngularOperator
open KWA3SliceEnergy KWCRadialInterface KWCRadialQuadratic KWCRadialEstimate
open scoped ContDiff Topology InnerProductSpace RealInnerProductSpace

namespace KWAngularCoreSymmetry

theorem coreInner_reduction {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ⟪J (corePoint hv hr), B (corePoint hw hs)⟫_ℝ
      = ∫ u, (⟪valueOutput v r u, bFiber (u : E3) (valueOutput w s u) (angularOutput w s u)⟫_ℝ) ∂σplus := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [valueRep_represents hv r, B_represents (corePoint hw hs),
    valueRep_represents hw s, angularRep_represents hw s] with u hu1 hu2 hu3 hu4
  show ⟪valueRep hv r u, B (corePoint hw hs) u⟫_ℝ = _
  rw [hu1, hu2]
  show ⟪valueOutput v r u, bFiber (u : E3) (valueRep hw s u) (angularRep hw s u)⟫_ℝ = _
  rw [hu3, hu4]

/-- The transposed inner product, same reduction (used for the symmetry statement's right-hand side). -/
theorem coreInner_reduction_swap {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ⟪B (corePoint hv hr), J (corePoint hw hs)⟫_ℝ
      = ∫ u, (⟪bFiber (u : E3) (valueOutput v r u) (angularOutput v r u), valueOutput w s u⟫_ℝ) ∂σplus := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [valueRep_represents hw s, B_represents (corePoint hv hr),
    valueRep_represents hv r, angularRep_represents hv r] with u hu1 hu2 hu3 hu4
  show ⟪B (corePoint hv hr) u, valueRep hw s u⟫_ℝ = _
  rw [hu1, hu2]
  show ⟪bFiber (u : E3) (valueRep hv r u) (angularRep hv r u), valueOutput w s u⟫_ℝ = _
  rw [hu3, hu4]

end KWAngularCoreSymmetry

#print axioms KWAngularCoreSymmetry.coreInner_reduction
#print axioms KWAngularCoreSymmetry.coreInner_reduction_swap
