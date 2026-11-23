import CAngularCoreShell

/-! # Eighth batch, helper A: global smoothness and compact support of the core shell lift

`coreShell v R s = liftV η₀ (coreProfile v R s)` is `C^∞` on the whole physical carrier and has
compact topological support.  Smoothness at positive height is the smooth local expression
`shellAmbient`; at non-positive height the lift vanishes on an open neighbourhood, either because
the point is inside the unit ball (bump shell `(1,2)`) or because it lies in the open low-height
cone `{w | w 2 < δ · rad w}` for the core's **own** separation constant `δ`
(`core_support_separation`).  No common equator cutoff over a family of cores is used. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularCoreShell

open MeasureTheory Measure Set Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWAngularCarrier KWValueCarrier KWAngularShellLift KWRegularityImports
open scoped ContDiff ENNReal Classical

variable {v : SliceCorrection}

/-! ## Positive height: the smooth local expression -/

theorem isOpen_posHeight : IsOpen {q : SpatialPoint | 0 < q 2} :=
  isOpen_lt continuous_const (continuous_apply 2)

/-- `rescale R` is `C^∞` at every point of positive Euclidean radius. -/
theorem rescale_contDiffAt (R : ℝ) {q : SpatialPoint} (hq : 0 < rad q) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (rescale R) q := by
  refine contDiffAt_pi.2 (fun i => ?_)
  have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun w : SpatialPoint => (rad w)⁻¹) q :=
    (rad_contDiffAt hq).inv hq.ne'
  have h2 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun w : SpatialPoint => w i) q :=
    (contDiff_apply ℝ ℝ i).contDiffAt
  exact contDiffAt_const.mul (h1.mul h2)

/-- The local expression is `C^∞` at every point of positive radius. -/
theorem shellAmbient_contDiffAt (hv : SliceCore v) (R : ℝ) (s : Slot) {q : SpatialPoint}
    (hq : 0 < rad q) : ContDiffAt ℝ (∞ : WithTop ℕ∞) (shellAmbient v R s) q := by
  have hη : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun w : SpatialPoint => η₀ (rad w)) q :=
    η₀_smooth.comp_contDiffAt q (rad_contDiffAt hq)
  have hg : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun w : SpatialPoint => sliceCoefficient v (rescale R w) s) q :=
    (sliceCoefficient_core v hv s).1.comp_contDiffAt q (rescale_contDiffAt R hq)
  exact hη.mul hg

theorem coreShell_contDiffAt_of_pos (hv : SliceCore v) (R : ℝ) (s : Slot) {q : SpatialPoint}
    (hq : 0 < q 2) : ContDiffAt ℝ (∞ : WithTop ℕ∞) (coreShell v R s) q := by
  have hev : coreShell v R s =ᶠ[𝓝 q] shellAmbient v R s :=
    eventuallyEq_of_mem (isOpen_posHeight.mem_nhds hq)
      (fun w hw => coreShell_eq_ambient (show 0 < w 2 from hw))
  exact (shellAmbient_contDiffAt hv R s (rad_pos_of_height hq)).congr_of_eventuallyEq hev

/-! ## Non-positive height: vanishing on an open neighbourhood -/

/-- On the open low-height cone `{w | w 2 < δ · rad w}` of the core's own `δ`, the lift vanishes:
at positive height the direction has height `< δ`, so the profile is zero; otherwise the zero
extension applies. -/
theorem coreShell_eq_zero_of_low_height {c d δ : ℝ}
    (hb : ∀ z ∈ tsupport (sliceValue v), c ≤ rad z ∧ rad z ≤ d ∧ δ * rad z ≤ z 2)
    {R : ℝ} (hR : 0 < R) (s : Slot) {w : SpatialPoint} (hw : w 2 < δ * rad w) :
    coreShell v R s w = 0 := by
  by_cases hpos : 0 < w 2
  · have hr : 0 < rad w := rad_pos_of_height hpos
    have hu : ((dirOf w hpos : sphere (0 : E3) 1) : E3) 2 < δ := by
      rw [dirOf_apply]
      have h1 : (rad w)⁻¹ * w 2 < (rad w)⁻¹ * (δ * rad w) :=
        mul_lt_mul_of_pos_left hw (inv_pos.2 hr)
      have h2 : (rad w)⁻¹ * (δ * rad w) = δ := by
        rw [mul_comm δ, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
      rwa [h2] at h1
    have h0 := coreProfile_eq_zero_of_height_lt (v := v) hb hR s hu
    unfold coreShell
    rw [liftV_apply, dif_pos (show w ∈ spatialH from hpos), h0, mul_zero]
  · exact coreShell_eq_zero_of_not_pos hpos

/-! ## The two theorems -/

/-- **Global smoothness** of the exact accepted lift of every core profile, for every positive
sampling radius and every scalar slot. -/
theorem coreShell_contDiff (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (coreShell v R s) := by
  obtain ⟨c, d, δ, _, _, hδ, _, hb⟩ := core_support_separation v hv
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : 0 < q 2
  · exact coreShell_contDiffAt_of_pos hv R s hq
  · by_cases hr : rad q < 1
    · have hopen : IsOpen {w : SpatialPoint | rad w < 1} :=
        isOpen_lt rad_continuous continuous_const
      have hev : coreShell v R s =ᶠ[𝓝 q] fun _ => (0:ℝ) :=
        eventuallyEq_of_mem (hopen.mem_nhds hr) (fun w hw =>
          coreShell_eq_zero_of_rad (fun h => absurd h.1 (not_lt.2 (show rad w < 1 from hw).le)))
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq hev
    · have hr0 : 0 < rad q := lt_of_lt_of_le one_pos (not_lt.1 hr)
      have hopen : IsOpen {w : SpatialPoint | w 2 < δ * rad w} :=
        isOpen_lt (continuous_apply 2) (continuous_const.mul rad_continuous)
      have hmem : q ∈ {w : SpatialPoint | w 2 < δ * rad w} := by
        show q 2 < δ * rad q
        have : 0 < δ * rad q := mul_pos hδ hr0
        linarith [not_lt.1 hq]
      have hev : coreShell v R s =ᶠ[𝓝 q] fun _ => (0:ℝ) :=
        eventuallyEq_of_mem (hopen.mem_nhds hmem) (fun w hw =>
          coreShell_eq_zero_of_low_height hb hR s (show w 2 < δ * rad w from hw))
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq hev

/-- **Compact support**: the lift vanishes outside the Euclidean ball of radius `2`, which sits
inside the compact sup-norm closed ball of radius `2` of the Pi carrier. -/
theorem coreShell_hasCompactSupport (R : ℝ) (s : Slot) : HasCompactSupport (coreShell v R s) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : SpatialPoint) 2) ?_
  intro q hq
  have hh : 0 < q 2 ∧ rad q ∈ Ioo (1:ℝ) 2 := coreShell_support_subset R s hq
  have h2 : rad q ≤ 2 := hh.2.2.le
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs]
  exact (abs_le_rad q i).trans h2

end KWAngularCoreShell

#print axioms KWAngularCoreShell.coreShell_contDiff
#print axioms KWAngularCoreShell.coreShell_hasCompactSupport
