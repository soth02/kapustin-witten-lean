import AngularLiftInterface

/-! # Packet 033, target 1 — `angularLift j v` is again an actual core field

Smoothness is proved in two regimes, exactly as `coordMul` is in review-032:

* where `0 < spatialR z` the vector field `V_j` is smooth and `fderiv ℝ f` is smooth, so the
  pairing `z ↦ (fderiv ℝ f z) (V_j z)` is smooth by `ContDiffAt.clm_apply`;
* where `spatialR z = 0` the point lies outside `tsupport (sliceValue v)` (the core is supported
  in the open upper half space `0 < z 2`), so `v` vanishes on a whole neighbourhood, every
  differential there is zero, and the lift is locally constant `0`.

Smoothness of `V_j` at the origin is never used.  Support containment is topological:
`support (sliceValue (angularLift j v)) ⊆ tsupport (sliceValue v)`. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWAngularLift033

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. `V_j` is smooth off the origin -/

theorem contDiffAt_spatialR {z : SpatialPoint} (hz : 0 < spatialR z) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) spatialR z :=
  (Real.contDiffAt_sqrt (radSq_pos hz).ne').comp z contDiff_radSq.contDiffAt

theorem Vfield_eq (j : Fin 3) :
    Vfield j = fun y : SpatialPoint =>
      spatialR y • (Pi.single j (1 : ℝ) : SpatialPoint) - ncoord j y • y := by
  funext y; simp only [Vfield, ncoord_apply]

theorem contDiffAt_Vfield (j : Fin 3) {z : SpatialPoint} (hz : 0 < spatialR z) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (Vfield j) z := by
  rw [Vfield_eq]
  exact ((contDiffAt_spatialR hz).smul contDiffAt_const).sub
    ((contDiffAt_ncoord j hz).smul contDiff_id.contDiffAt)

/-! ## 2. The component functions of the correction -/

theorem contDiff_comp_fst (v : SliceCorrection) (hv : SliceCore v) (c : Fin 4) (l : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : SpatialPoint => v.1 q c l) :=
  contDiff_pi.1 (contDiff_pi.1 (contDiff_fst.comp hv.1) c) l

theorem contDiff_comp_snd (v : SliceCorrection) (hv : SliceCore v) (c : Fin 4) (l : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : SpatialPoint => v.2 q c l) :=
  contDiff_pi.1 (contDiff_pi.1 (contDiff_snd.comp hv.1) c) l

/-- The pairing `z ↦ (D f z)(V_j z)` is smooth wherever the radius is positive. -/
theorem contDiffAt_pairing {f : SpatialPoint → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (j : Fin 3) {z : SpatialPoint} (hz : 0 < spatialR z) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y : SpatialPoint => fderiv ℝ f y (Vfield j y)) z :=
  (hf.fderiv_right (by simp)).contDiffAt.clm_apply (contDiffAt_Vfield j hz)

/-! ## 3. Vanishing off the topological support of `v` -/

theorem sliceValue_angularLift_eq_zero (j : Fin 3) (v : SliceCorrection) {z : SpatialPoint}
    (hz : z ∉ tsupport (sliceValue v)) : sliceValue (angularLift j v) z = 0 := by
  have hU : (tsupport (sliceValue v))ᶜ ∈ 𝓝 z := (isClosed_closure.isOpen_compl).mem_nhds hz
  have hcomp : ∀ (c : Fin 4) (l : Fin 3),
      (fun q : SpatialPoint => v.1 q c l) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    intro c l
    filter_upwards [hU] with y hy
    have hys : y ∉ Function.support (sliceValue v) := fun hs => hy (subset_closure hs)
    have h0 : sliceValue v y = 0 := by simpa [Function.mem_support, not_not] using hys
    have h1 : v.1 y = 0 := congrArg Prod.fst h0
    simpa using congrFun (congrFun h1 c) l
  have hcomp2 : ∀ (c : Fin 4) (l : Fin 3),
      (fun q : SpatialPoint => v.2 q c l) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    intro c l
    filter_upwards [hU] with y hy
    have hys : y ∉ Function.support (sliceValue v) := fun hs => hy (subset_closure hs)
    have h0 : sliceValue v y = 0 := by simpa [Function.mem_support, not_not] using hys
    have h2 : v.2 y = 0 := congrArg Prod.snd h0
    simpa using congrFun (congrFun h2 c) l
  have hd1 : ∀ (c : Fin 4) (l : Fin 3), fderiv ℝ (fun q : SpatialPoint => v.1 q c l) z = 0 := by
    intro c l; rw [(hcomp c l).fderiv_eq]; simp
  have hd2 : ∀ (c : Fin 4) (l : Fin 3), fderiv ℝ (fun q : SpatialPoint => v.2 q c l) z = 0 := by
    intro c l; rw [(hcomp2 c l).fderiv_eq]; simp
  ext <;> simp [sliceValue, angularLift, hd1, hd2]

theorem support_angularLift_subset (j : Fin 3) (v : SliceCorrection) :
    Function.support (sliceValue (angularLift j v)) ⊆ tsupport (sliceValue v) := by
  intro z hz
  by_contra hcon
  exact hz (sliceValue_angularLift_eq_zero j v hcon)

theorem tsupport_angularLift_subset (j : Fin 3) (v : SliceCorrection) :
    tsupport (sliceValue (angularLift j v)) ⊆ tsupport (sliceValue v) :=
  closure_minimal (support_angularLift_subset j v) isClosed_closure

/-! ## 4. Smoothness of the lift -/

theorem contDiff_sliceValue_angularLift {v : SliceCorrection} (hv : SliceCore v) (j : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (sliceValue (angularLift j v)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : 0 < spatialR z
  · have hfun : sliceValue (angularLift j v) = fun y : SpatialPoint =>
        ((fun c l => fderiv ℝ (fun q : SpatialPoint => v.1 q c l) y (Vfield j y) : Fields),
         (fun c l => fderiv ℝ (fun q : SpatialPoint => v.2 q c l) y (Vfield j y) : Fields)) := rfl
    rw [hfun]
    refine ContDiffAt.prodMk ?_ ?_
    · exact contDiffAt_pi.2 fun c => contDiffAt_pi.2 fun l =>
        contDiffAt_pairing (contDiff_comp_fst v hv c l) j hz
    · exact contDiffAt_pi.2 fun c => contDiffAt_pi.2 fun l =>
        contDiffAt_pairing (contDiff_comp_snd v hv c l) j hz
  · have hnn : 0 ≤ spatialR z := by rw [spatialR_eq_sqrt]; exact Real.sqrt_nonneg _
    have hz0 : spatialR z = 0 := le_antisymm (not_lt.mp hz) hnn
    have hnot : z ∉ tsupport (sliceValue v) := by
      intro hmem
      have h2 : 0 < z 2 := hv.2.2 hmem
      have hr2 : 0 < radSq z := by
        have e0 := sq_nonneg (z 0); have e1 := sq_nonneg (z 1)
        simp only [radSq]; nlinarith
      rw [← sq_spatialR, hz0] at hr2
      simp at hr2
    have hU : (tsupport (sliceValue v))ᶜ ∈ 𝓝 z :=
      (isClosed_closure.isOpen_compl).mem_nhds hnot
    have heq : sliceValue (angularLift j v) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hU] with y hy
      exact sliceValue_angularLift_eq_zero j v hy
    exact contDiffAt_const.congr_of_eventuallyEq heq

/-- **Target 1 — `angularLift j v` is again a core field.** -/
theorem angularLift_core {v : SliceCorrection} (hv : SliceCore v) (j : Fin 3) :
    SliceCore (angularLift j v) :=
  ⟨contDiff_sliceValue_angularLift hv j,
   IsCompact.of_isClosed_subset hv.2.1 isClosed_closure (tsupport_angularLift_subset j v),
   (tsupport_angularLift_subset j v).trans hv.2.2⟩

end KWAngularLift033

end

#print axioms KWAngularLift033.angularLift_core
#print axioms KWAngularLift033.support_angularLift_subset
#print axioms KWAngularLift033.contDiff_sliceValue_angularLift
