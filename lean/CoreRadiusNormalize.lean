import CCoreLinearInterface

/-! # Packet 010, helper A: normalizing the sampling radius to one

For a core `v` and a positive radius `r`, the rescaled correction `rescaleToOne r v` is again a
core, and its value and angular representatives at radius `1` are the original representatives at
radius `r`.  Smoothness and compact support come through the invertible dilation `q ↦ r • q`;
positive height uses `r > 0`.  The angular equality is obtained from the value equality through the
accepted uniqueness theorem `angularRep_eq_of_valueRep_eq_any`, not by a new chain-rule proof. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularCoreLinear

open MeasureTheory Measure Set Metric Filter
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWCSliceJets
open KWAngularCarrier KWValueCarrier KWAngularCoreUnique KWRegularityImports
open scoped ContDiff

/-- The dilation of `SpatialPoint` by a nonzero scalar, as a homeomorphism. -/
def dilation (r : ℝ) (hr : r ≠ 0) : SpatialPoint ≃ₜ SpatialPoint :=
  Homeomorph.smulOfNeZero r hr

theorem dilation_apply (r : ℝ) (hr : r ≠ 0) (q : SpatialPoint) : dilation r hr q = r • q := rfl

theorem sliceValue_rescaleToOne_comp (r : ℝ) (hr : r ≠ 0) (v : SliceCorrection) :
    sliceValue (rescaleToOne r v) = sliceValue v ∘ dilation r hr := rfl

theorem contDiff_sliceValue_rescaleToOne {v : SliceCorrection} (hv : SliceCore v) (r : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (sliceValue (rescaleToOne r v)) := by
  rw [sliceValue_rescaleToOne_eq]
  exact hv.1.comp (contDiff_const_smul r)

theorem hasCompactSupport_sliceValue_rescaleToOne {v : SliceCorrection} (hv : SliceCore v)
    {r : ℝ} (hr : r ≠ 0) : HasCompactSupport (sliceValue (rescaleToOne r v)) := by
  rw [sliceValue_rescaleToOne_comp r hr]
  exact hv.2.1.comp_homeomorph (dilation r hr)

theorem tsupport_rescaleToOne_subset (r : ℝ) (hr : r ≠ 0) (v : SliceCorrection) :
    tsupport (sliceValue (rescaleToOne r v)) ⊆ (dilation r hr) ⁻¹' tsupport (sliceValue v) := by
  rw [sliceValue_rescaleToOne_comp r hr]
  refine closure_minimal ?_ ((isClosed_tsupport _).preimage (dilation r hr).continuous)
  rw [Function.support_comp_eq_preimage]
  exact preimage_mono subset_closure

theorem tsupport_rescaleToOne_subset_spatialH {v : SliceCorrection} (hv : SliceCore v)
    {r : ℝ} (hr : 0 < r) : tsupport (sliceValue (rescaleToOne r v)) ⊆ spatialH := by
  intro q hq
  have hmem : r • q ∈ tsupport (sliceValue v) := tsupport_rescaleToOne_subset r hr.ne' v hq
  have hpos : 0 < (r • q) 2 := hv.2.2 hmem
  have hmul : (r • q) 2 = r * q 2 := rfl
  rw [hmul] at hpos
  exact pos_of_mul_pos_right hpos hr.le

/-- **The rescaled correction is a core** for every positive radius. -/
theorem sliceCore_rescaleToOne {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    SliceCore (rescaleToOne r v) :=
  ⟨contDiff_sliceValue_rescaleToOne hv r, hasCompactSupport_sliceValue_rescaleToOne hv hr.ne',
    tsupport_rescaleToOne_subset_spatialH hv hr⟩

/-- The unit-radius value profile of the rescaled correction is the radius-`r` profile. -/
theorem valueOutput_rescaleToOne (v : SliceCorrection) (r : ℝ) :
    valueOutput (rescaleToOne r v) 1 = valueOutput v r := by
  funext u
  refine PiLp.ext (fun s => ?_)
  simp only [valueOutput_apply, sliceCoefficient_rescaleToOne, smul_polarR_one]

/-- **Value representative at radius one equals the original at radius `r`.** -/
theorem valueRep_rescaleToOne {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    valueRep (sliceCore_rescaleToOne hv hr) 1 = valueRep hv r := by
  refine Lp.ext ((valueRep_represents (sliceCore_rescaleToOne hv hr) 1).trans ?_)
  rw [valueOutput_rescaleToOne]
  exact (valueRep_represents hv r).symm

/-- **Angular representative at radius one equals the original at radius `r`**, through the
accepted core uniqueness theorem. -/
theorem angularRep_rescaleToOne {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    angularRep (sliceCore_rescaleToOne hv hr) 1 = angularRep hv r :=
  angularRep_eq_of_valueRep_eq_any (sliceCore_rescaleToOne hv hr) hv (valueRep_rescaleToOne hv hr)

end KWAngularCoreLinear

#print axioms KWAngularCoreLinear.sliceCore_rescaleToOne
#print axioms KWAngularCoreLinear.valueOutput_rescaleToOne
#print axioms KWAngularCoreLinear.valueRep_rescaleToOne
#print axioms KWAngularCoreLinear.angularRep_rescaleToOne
