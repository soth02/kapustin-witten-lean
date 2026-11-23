import CAngularCoreUnique

/-! # Packet 010 frozen interface: radius normalization of a slice correction

The single shared definition of this packet.  `rescaleToOne r v` precomposes both actual slice
fields with the dilation `q ↦ r • q` of `SpatialPoint = Fin 3 → ℝ`; there is no amplitude factor.
Everything else in this file is a definitional unfolding.  Nothing here assumes or asserts that
the core relation is linear. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularCoreLinear

open MeasureTheory Measure Set Metric Filter
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWCSliceJets
open KWAngularCarrier KWValueCarrier KWAngularCoreUnique KWRegularityImports
open scoped ContDiff

/-- **Frozen normalization.**  Componentwise precomposition with the dilation by `r`. -/
noncomputable def rescaleToOne (r : ℝ) (v : SliceCorrection) : SliceCorrection :=
  (fun q => v.1 (r • q), fun q => v.2 (r • q))

theorem rescaleToOne_fst (r : ℝ) (v : SliceCorrection) (q : SpatialPoint) :
    (rescaleToOne r v).1 q = v.1 (r • q) := rfl

theorem rescaleToOne_snd (r : ℝ) (v : SliceCorrection) (q : SpatialPoint) :
    (rescaleToOne r v).2 q = v.2 (r • q) := rfl

/-- The slice value of the rescaled correction is the original slice value at the dilated point. -/
theorem sliceValue_rescaleToOne (r : ℝ) (v : SliceCorrection) (q : SpatialPoint) :
    sliceValue (rescaleToOne r v) q = sliceValue v (r • q) := rfl

theorem sliceValue_rescaleToOne_eq (r : ℝ) (v : SliceCorrection) :
    sliceValue (rescaleToOne r v) = fun q => sliceValue v (r • q) := rfl

/-- Every slot coefficient transports the same way. -/
theorem sliceCoefficient_rescaleToOne (r : ℝ) (v : SliceCorrection) (q : SpatialPoint) (s : Slot) :
    sliceCoefficient (rescaleToOne r v) q s = sliceCoefficient v (r • q) s := rfl

/-- The dilated unit-radius sample point is the radius-`r` sample point. -/
theorem smul_polarR_one (r : ℝ) (u : sphere (0 : E3) 1) : r • polarR 1 u = polarR r u := by
  ext i
  simp [polarR_smul_apply]

end KWAngularCoreLinear

#print axioms KWAngularCoreLinear.smul_polarR_one
