import CAngularShellBump
import CValueCarrier

/-! # Eighth batch, interface: the smooth core shell lift and its local expression

For a core `hv : SliceCore v`, sampling radius `R`, scalar slot `s`, the angular profile
`coreProfile v R s u = valueOutput v R u s = sliceCoefficient v (polarR R u) s` and the **exact
accepted lift** `coreShell v R s = liftV η₀ (coreProfile v R s)` (batch 007), i.e.

    coreShell v R s q = η₀ (rad q) · sliceCoefficient v (R · q / rad q) s   on `spatialH`, `0` elsewhere.

This module fixes the shared vocabulary of packet 008 (no new mathematics beyond pointwise
rewriting and one support consequence of the accepted `core_support_separation`):

* `rescale R q = R • q / rad q` as a physical-carrier point, `polarR R (dirOf q hq) = rescale R q`;
* `shellAmbient v R s q = η₀ (rad q) * sliceCoefficient v (rescale R q) s`, the smooth local
  expression, equal to `coreShell` at positive height;
* vanishing of `coreShell` at non-positive height, outside the bump shell `(1,2)`, and — via the
  core's own support separation `δ` — of the profile at directions of height `< δ`.

Smoothness/compact support (`CAngularCoreShellRegular`) and the coordinate derivative identity
(`CAngularCoreShellDeriv`) are built on top of this interface.  Nothing here is a null-limit,
closability, graph, symmetry or existence statement. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularCoreShell

open MeasureTheory Measure Set Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWAngularCarrier KWValueCarrier KWAngularShellLift KWRegularityImports
open scoped ContDiff ENNReal Classical

variable {v : SliceCorrection}

/-! ## The frozen objects -/

/-- The scalar slot-`s` angular profile of the core at sampling radius `R`: the actual
`valueOutput` component. -/
noncomputable def coreProfile (v : SliceCorrection) (R : ℝ) (s : Slot) : sphere (0 : E3) 1 → ℝ :=
  fun u => valueOutput v R u s

theorem coreProfile_apply (R : ℝ) (s : Slot) (u : sphere (0 : E3) 1) :
    coreProfile v R s u = sliceCoefficient v (polarR R u) s := rfl

/-- **The exact accepted lift** of the core profile with the concrete smooth bump `η₀`. -/
noncomputable def coreShell (v : SliceCorrection) (R : ℝ) (s : Slot) : SpatialPoint → ℝ :=
  liftV η₀ (coreProfile v R s)

theorem coreShell_def (R : ℝ) (s : Slot) : coreShell v R s = liftV η₀ (coreProfile v R s) := rfl

/-- The rescaled point `R · q / rad q` on the physical carrier (componentwise). -/
noncomputable def rescale (R : ℝ) (q : SpatialPoint) : SpatialPoint :=
  fun i => R * ((rad q)⁻¹ * q i)

theorem rescale_apply (R : ℝ) (q : SpatialPoint) (i : Fin 3) :
    rescale R q i = R * ((rad q)⁻¹ * q i) := rfl

/-- The smooth local expression of the lift (meaningful at positive height). -/
noncomputable def shellAmbient (v : SliceCorrection) (R : ℝ) (s : Slot) (q : SpatialPoint) : ℝ :=
  η₀ (rad q) * sliceCoefficient v (rescale R q) s

/-! ## Pointwise bridges to the accepted polar objects -/

theorem mem_spatialH_iff (q : SpatialPoint) : q ∈ spatialH ↔ 0 < q 2 := Iff.rfl

/-- Coordinates of the accepted direction map. -/
theorem dirOf_apply (q : SpatialPoint) (hq : 0 < q 2) (i : Fin 3) :
    (dirOf q hq : E3) i = (rad q)⁻¹ * q i := rfl

/-- Sampling the direction of `q` at radius `R` is the rescaled point. -/
theorem polarR_dirOf (R : ℝ) (q : SpatialPoint) (hq : 0 < q 2) :
    polarR R (dirOf q hq) = rescale R q := by
  funext i; rfl

/-- At positive height the lift is the smooth local expression. -/
theorem coreShell_eq_ambient {R : ℝ} {s : Slot} {q : SpatialPoint} (hq : 0 < q 2) :
    coreShell v R s q = shellAmbient v R s q := by
  unfold coreShell shellAmbient
  rw [liftV_apply, dif_pos (show q ∈ spatialH from hq), coreProfile_apply, polarR_dirOf]

/-- At non-positive height the lift is zero (the zero extension). -/
theorem coreShell_eq_zero_of_not_pos {R : ℝ} {s : Slot} {q : SpatialPoint} (hq : ¬ 0 < q 2) :
    coreShell v R s q = 0 := by
  unfold coreShell
  rw [liftV_apply, dif_neg (show q ∉ spatialH from hq)]

/-- Outside the bump shell `1 < rad q < 2` the lift is zero. -/
theorem coreShell_eq_zero_of_rad {R : ℝ} {s : Slot} {q : SpatialPoint} (hq : rad q ∉ Ioo (1:ℝ) 2) :
    coreShell v R s q = 0 := by
  unfold coreShell
  rw [liftV_apply]
  split_ifs with h
  · rw [η₀_admissible.eq_zero_of_not_mem hq, zero_mul]
  · rfl

theorem shellAmbient_eq_zero_of_rad {R : ℝ} {s : Slot} {q : SpatialPoint} (hq : rad q ∉ Ioo (1:ℝ) 2) :
    shellAmbient v R s q = 0 := by
  unfold shellAmbient
  rw [η₀_admissible.eq_zero_of_not_mem hq, zero_mul]

/-- Nonvanishing of the lift forces positive height and `rad q ∈ (1,2)`. -/
theorem coreShell_support_subset (R : ℝ) (s : Slot) :
    Function.support (coreShell v R s) ⊆ {q | 0 < q 2 ∧ rad q ∈ Ioo (1:ℝ) 2} := by
  intro q hq
  refine ⟨?_, ?_⟩
  · by_contra h; exact hq (coreShell_eq_zero_of_not_pos h)
  · by_contra h; exact hq (coreShell_eq_zero_of_rad h)

/-! ## The core's own equator separation, transported to the profile -/

/-- If the direction's height is below the core's separation constant `δ`, the profile vanishes.
This is the accepted `core_support_separation` read on the sampled ray; the sampling radius must be
positive and `δ` is the core's own constant (no common constant over a sequence is used). -/
theorem coreProfile_eq_zero_of_height_lt {c d δ : ℝ}
    (hb : ∀ z ∈ tsupport (sliceValue v), c ≤ rad z ∧ rad z ≤ d ∧ δ * rad z ≤ z 2)
    {R : ℝ} (hR : 0 < R) (s : Slot) {u : sphere (0 : E3) 1} (hu : (u : E3) 2 < δ) :
    coreProfile v R s u = 0 := by
  have hn : polarR R u ∉ tsupport (sliceValue v) := by
    intro hmem
    obtain ⟨_, _, h3⟩ := hb _ hmem
    rw [rad_polarR hR u] at h3
    have hh : polarR R u 2 = R * (u : E3) 2 := rfl
    rw [hh] at h3
    have : δ ≤ (u : E3) 2 := le_of_mul_le_mul_left (by linarith [h3]) hR
    linarith
  have h0 := valueOutput_eq_zero_of_nmem (v := v) hn
  show valueOutput v R u s = 0
  rw [h0]; rfl

/-- The sampled point of any direction with height below `δ` lies outside the core support
(same content, stated for the derivative consumer). -/
theorem polarR_nmem_tsupport_of_height_lt (v : SliceCorrection) {c d δ : ℝ}
    (hb : ∀ z ∈ tsupport (sliceValue v), c ≤ rad z ∧ rad z ≤ d ∧ δ * rad z ≤ z 2)
    {R : ℝ} (hR : 0 < R) {u : sphere (0 : E3) 1} (hu : (u : E3) 2 < δ) :
    polarR R u ∉ tsupport (sliceValue v) := by
  intro hmem
  obtain ⟨_, _, h3⟩ := hb _ hmem
  rw [rad_polarR hR u] at h3
  have hh : polarR R u 2 = R * (u : E3) 2 := rfl
  rw [hh] at h3
  have : δ ≤ (u : E3) 2 := le_of_mul_le_mul_left (by linarith [h3]) hR
  linarith

/-! ## Smoothness of the Euclidean radius away from the origin -/

theorem sumSq_contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : SpatialPoint => ∑ i : Fin 3, (q i) ^ 2) :=
  ContDiff.sum (fun i _ => (contDiff_apply ℝ ℝ i).pow 2)

theorem rad_sq (q : SpatialPoint) (hq : 0 ≤ ∑ i : Fin 3, (q i) ^ 2) :
    rad q ^ 2 = ∑ i : Fin 3, (q i) ^ 2 := by
  unfold rad; exact Real.sq_sqrt hq

theorem sumSq_pos_of_rad_pos {q : SpatialPoint} (hq : 0 < rad q) : 0 < ∑ i : Fin 3, (q i) ^ 2 := by
  have h := rad_sq q (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  rw [← h]; positivity

/-- `rad` is `C^∞` at every point of positive radius. -/
theorem rad_contDiffAt {q : SpatialPoint} (hq : 0 < rad q) : ContDiffAt ℝ (∞ : WithTop ℕ∞) rad q := by
  have hS : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun q : SpatialPoint => ∑ i : Fin 3, (q i) ^ 2) q :=
    sumSq_contDiff.contDiffAt
  have hs : ContDiffAt ℝ (∞ : WithTop ℕ∞) (√·) (∑ i : Fin 3, (q i) ^ 2) :=
    Real.contDiffAt_sqrt (sumSq_pos_of_rad_pos hq).ne'
  exact hs.comp q hS

theorem rad_pos_of_pos_height {q : SpatialPoint} (hq : 0 < q 2) : 0 < rad q := rad_pos_of_height hq

end KWAngularCoreShell

#print axioms KWAngularCoreShell.coreShell_eq_ambient
#print axioms KWAngularCoreShell.coreProfile_eq_zero_of_height_lt
#print axioms KWAngularCoreShell.rad_contDiffAt
