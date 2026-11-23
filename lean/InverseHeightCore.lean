import SingularInterface

/-! # Packet 035, helper lane A — the inverse-height spatial multiplier `heightMul`

Mirrors review-032 `coordMul` / `contDiff_sliceValue_coordMul` / `coordMul_core`, with the
coordinate `ncoord k` replaced by the singular multiplier

    mu c0 cX cY z = (c0 * spatialR z + cX * z 0 + cY * z 1) / z 2 .

`mu` is NOT globally smooth; it is smooth exactly where `0 < spatialR z` and `z 2 ≠ 0`, and every
other point is outside `tsupport (sliceValue v)` for a core field `v`, by `hv.2.2`. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWSingular035A

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The multiplier -/

/-- The inverse-height affine multiplier `(c0 r + cX z₀ + cY z₁)/z₂`. -/
noncomputable def mu (c0 cX cY : ℝ) (z : SpatialPoint) : ℝ :=
  (c0 * spatialR z + cX * z 0 + cY * z 1) / z 2

@[simp] theorem mu_apply (c0 cX cY : ℝ) (z : SpatialPoint) :
    mu c0 cX cY z = (c0 * spatialR z + cX * z 0 + cY * z 1) / z 2 := rfl

/-- `heightMul c0 cX cY v` multiplies both components of `v` by `mu c0 cX cY`. -/
noncomputable def heightMul (c0 cX cY : ℝ) (v : SliceCorrection) : SliceCorrection :=
  (fun z c l => mu c0 cX cY z * v.1 z c l, fun z c l => mu c0 cX cY z * v.2 z c l)

@[simp] theorem sliceCoefficient_heightMul (c0 cX cY : ℝ) (v : SliceCorrection)
    (z : SpatialPoint) (s : Slot) :
    sliceCoefficient (heightMul c0 cX cY v) z s = mu c0 cX cY z * sliceCoefficient v z s := by
  obtain ⟨s1, s2, s3⟩ := s
  fin_cases s1 <;> simp [sliceCoefficient, heightMul]

theorem slotFun_heightMul (c0 cX cY : ℝ) (v : SliceCorrection) (a : Slot) (z : SpatialPoint) :
    slotFun (heightMul c0 cX cY v) a z = mu c0 cX cY z * slotFun v a z := by
  simp only [slotFun_apply, sliceCoefficient_heightMul]

/-! ## 2. Smoothness of the multiplier off the axis and off the equator -/

theorem contDiffAt_spatialR {z : SpatialPoint} (hz : 0 < spatialR z) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) spatialR z := by
  have hpos : 0 < radSq z := radSq_pos hz
  have hs : ContDiffAt ℝ (∞ : WithTop ℕ∞) Real.sqrt (radSq z) := Real.contDiffAt_sqrt hpos.ne'
  exact hs.comp z contDiff_radSq.contDiffAt

theorem contDiffAt_mu (c0 cX cY : ℝ) {z : SpatialPoint} (hz : 0 < spatialR z) (h2 : z 2 ≠ 0) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (mu c0 cX cY) z := by
  have hnum : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun y : SpatialPoint => c0 * spatialR y + cX * y 0 + cY * y 1) z :=
    ((contDiffAt_const.mul (contDiffAt_spatialR hz)).add
        (contDiffAt_const.mul (contDiff_coord 0).contDiffAt)).add
      (contDiffAt_const.mul (contDiff_coord 1).contDiffAt)
  exact hnum.div (contDiff_coord 2).contDiffAt h2

/-! ## 3. `heightMul` preserves the core class -/

theorem sliceValue_heightMul_eq_zero (c0 cX cY : ℝ) (v : SliceCorrection) {z : SpatialPoint}
    (hz : sliceValue v z = 0) : sliceValue (heightMul c0 cX cY v) z = 0 := by
  have h1 : v.1 z = 0 := congrArg Prod.fst hz
  have h2 : v.2 z = 0 := congrArg Prod.snd hz
  ext <;> simp [sliceValue, heightMul, h1, h2]

theorem support_heightMul_subset (c0 cX cY : ℝ) (v : SliceCorrection) :
    Function.support (sliceValue (heightMul c0 cX cY v)) ⊆ Function.support (sliceValue v) := by
  intro z hz
  by_contra hcon
  exact hz (sliceValue_heightMul_eq_zero c0 cX cY v
    (by simpa [Function.mem_support, not_not] using hcon))

theorem contDiff_sliceValue_heightMul {v : SliceCorrection} (hv : SliceCore v) (c0 cX cY : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (sliceValue (heightMul c0 cX cY v)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : 0 < spatialR z ∧ z 2 ≠ 0
  · have hn := contDiffAt_mu c0 cX cY hz.1 hz.2
    have hvv : ContDiffAt ℝ (∞ : WithTop ℕ∞) (sliceValue v) z := hv.1.contDiffAt
    have hfun : sliceValue (heightMul c0 cX cY v)
        = fun y : SpatialPoint =>
            (mu c0 cX cY y • (sliceValue v y).1, mu c0 cX cY y • (sliceValue v y).2) := by
      funext y
      ext <;> simp [sliceValue, heightMul]
    rw [hfun]
    exact (hn.smul hvv.fst).prodMk (hn.smul hvv.snd)
  · have hnot : z ∉ tsupport (sliceValue v) := by
      intro hmem
      have h2 : 0 < z 2 := hv.2.2 hmem
      have hr2 : 0 < radSq z := by
        have e0 := sq_nonneg (z 0); have e1 := sq_nonneg (z 1)
        simp only [radSq]; nlinarith
      have hR : 0 < spatialR z := by
        rw [spatialR_eq_sqrt]; exact Real.sqrt_pos.mpr hr2
      exact hz ⟨hR, ne_of_gt h2⟩
    have hU : (tsupport (sliceValue v))ᶜ ∈ 𝓝 z :=
      (isClosed_closure.isOpen_compl).mem_nhds hnot
    have heq : sliceValue (heightMul c0 cX cY v) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hU] with y hy
      refine sliceValue_heightMul_eq_zero c0 cX cY v ?_
      have hys : y ∉ Function.support (sliceValue v) := fun hs => hy (subset_closure hs)
      simpa [Function.mem_support, not_not] using hys
    exact contDiffAt_const.congr_of_eventuallyEq heq

/-- **`heightMul c0 cX cY v` is again a core field.** -/
theorem heightMul_core {v : SliceCorrection} (hv : SliceCore v) (c0 cX cY : ℝ) :
    SliceCore (heightMul c0 cX cY v) :=
  ⟨contDiff_sliceValue_heightMul hv c0 cX cY,
   hv.2.1.mono (support_heightMul_subset c0 cX cY v),
   subset_trans (closure_mono (support_heightMul_subset c0 cX cY v)) hv.2.2⟩

/-! ## 4. The sampled value on a ray -/

theorem mu_polarR (c0 cX cY : ℝ) {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) :
    mu c0 cX cY (polarR r u)
      = (c0 + cX * (u : E3) 0 + cY * (u : E3) 1) / (u : E3) 2 := by
  have hR : spatialR (polarR r u) = r := spatialR_polarR u hr
  simp only [mu_apply, hR, polarR_smul_apply]
  rw [show c0 * r + cX * (r * (u : E3) 0) + cY * (r * (u : E3) 1)
        = r * (c0 + cX * (u : E3) 0 + cY * (u : E3) 1) by ring]
  exact mul_div_mul_left _ _ hr.ne'

theorem slotFun_heightMul_polarR (c0 cX cY : ℝ) (v : SliceCorrection) (a : Slot)
    {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) :
    slotFun (heightMul c0 cX cY v) a (polarR r u)
      = ((c0 + cX * (u : E3) 0 + cY * (u : E3) 1) / (u : E3) 2) * slotFun v a (polarR r u) := by
  rw [slotFun_heightMul, mu_polarR c0 cX cY hr u]

end KWSingular035A

end

#print axioms KWSingular035A.heightMul_core
#print axioms KWSingular035A.slotFun_heightMul_polarR
