import HardyWeightInterface

/-! # Packet 025 (Helper A): regularity of the weighted product `F · W_j`

`F = coreShell v R s` (review-008) is globally `C^∞` with compact support; the rational Hardy weight
`W_j = hardyWeight j` is only smooth on the open half-space `0 < q 2`.  The product is nevertheless globally
`C^∞`, by the accepted local-glue argument of review-008 `coreShell_contDiff`: at positive height both
factors are `C^∞` at the point, and on the two open zero regions of `F` the product is eventually `0`.
No global smoothness of `W_j` itself is claimed.
-/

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

variable {v : SliceCorrection}

/-- `sumSq` is globally `C^∞` (it is literally the review-008 polynomial). -/
theorem sumSq_contDiff' : ContDiff ℝ (∞ : WithTop ℕ∞) sumSq := by
  have h := sumSq_contDiff
  exact h

/-- The Hardy weight is `C^∞` at every point of positive height. -/
theorem hardyWeight_contDiffAt_of_pos (j : Fin 3) {q : SpatialPoint} (hq : 0 < q 2) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (hardyWeight j) q := by
  have hS : sumSq q ≠ 0 := (sumSq_pos_of_height hq).ne'
  have h2 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun w : SpatialPoint => w 2) q :=
    (contDiff_apply ℝ ℝ 2).contDiffAt
  have hj : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun w : SpatialPoint => w j) q :=
    (contDiff_apply ℝ ℝ j).contDiffAt
  have hSS : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun w : SpatialPoint => 2 * sumSq w) q :=
    contDiffAt_const.mul sumSq_contDiff'.contDiffAt
  have hB : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun w : SpatialPoint => w j / (2 * sumSq w)) q :=
    hj.div hSS (by simpa using hS)
  have hA : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun w : SpatialPoint => (if j = 2 then 1 / (2 * w 2) else 0)) q := by
    by_cases hj2 : j = 2
    · simp only [hj2, if_true]
      exact contDiffAt_const.div (contDiffAt_const.mul h2) (by simpa using hq.ne')
    · simp only [hj2, if_false]
      exact contDiffAt_const
  exact hA.sub hB

/-- **Global smoothness** of `F · W_j`: mirror of review-008 `coreShell_contDiff`. -/
theorem coreShell_mul_hardyWeight_contDiff (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) (j : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : SpatialPoint => coreShell v R s q * hardyWeight j q) := by
  obtain ⟨c, d, δ, _, _, hδ, _, hb⟩ := core_support_separation v hv
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : 0 < q 2
  · exact (coreShell_contDiffAt_of_pos hv R s hq).mul (hardyWeight_contDiffAt_of_pos j hq)
  · by_cases hr : rad q < 1
    · have hopen : IsOpen {w : SpatialPoint | rad w < 1} :=
        isOpen_lt rad_continuous continuous_const
      have hev : (fun w : SpatialPoint => coreShell v R s w * hardyWeight j w) =ᶠ[𝓝 q]
          fun _ => (0:ℝ) :=
        eventuallyEq_of_mem (hopen.mem_nhds hr) (fun w hw => by
          have h0 : coreShell v R s w = 0 :=
            coreShell_eq_zero_of_rad (fun h => absurd h.1 (not_lt.2 (show rad w < 1 from hw).le))
          show coreShell v R s w * hardyWeight j w = 0
          rw [h0, zero_mul])
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq hev
    · have hr0 : 0 < rad q := lt_of_lt_of_le one_pos (not_lt.1 hr)
      have hopen : IsOpen {w : SpatialPoint | w 2 < δ * rad w} :=
        isOpen_lt (continuous_apply 2) (continuous_const.mul rad_continuous)
      have hmem : q ∈ {w : SpatialPoint | w 2 < δ * rad w} := by
        show q 2 < δ * rad q
        have : 0 < δ * rad q := mul_pos hδ hr0
        linarith [not_lt.1 hq]
      have hev : (fun w : SpatialPoint => coreShell v R s w * hardyWeight j w) =ᶠ[𝓝 q]
          fun _ => (0:ℝ) :=
        eventuallyEq_of_mem (hopen.mem_nhds hmem) (fun w hw => by
          have h0 : coreShell v R s w = 0 :=
            coreShell_eq_zero_of_low_height hb hR s (show w 2 < δ * rad w from hw)
          show coreShell v R s w * hardyWeight j w = 0
          rw [h0, zero_mul])
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq hev

/-- **Compact support** of `F · W_j`, inherited from the left factor. -/
theorem coreShell_mul_hardyWeight_hasCompactSupport (R : ℝ) (s : Slot) (j : Fin 3) :
    HasCompactSupport (fun q : SpatialPoint => coreShell v R s q * hardyWeight j q) :=
  (coreShell_hasCompactSupport (v := v) R s).mul_right (f' := hardyWeight j)

end KWReverseCore

#print axioms KWReverseCore.coreShell_mul_hardyWeight_contDiff
#print axioms KWReverseCore.coreShell_mul_hardyWeight_hasCompactSupport
