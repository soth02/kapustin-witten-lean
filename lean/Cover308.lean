import Seam287

/-!
# Job energy-stepc3-s12-cover-repair-lean-308: the corrected S12 cover Prop (repair of 287)

Review 287 (REVIEW.md:64-70, item 1) names the changed mechanism: the region clause is read on
`U j ∩ KWA3SliceCore.spatialH` (the written 080 G2-G4 strips are relatively open in `cl X`), so ambient-open
`U j` may contain boundary points `z 2 = 0`.  `glue_sum`, `GlueAnalytic`, `phi`, the leaf Props and `seamR`
are the accepted 287 objects, imported from the reviewed 287 oleans and never re-proved.

`c1_point_region` is the non-refutation row: the 287 R1 witness `(dp = 7R/4, dD = 1, z = (0, 7R/4, 0))` now lies
in an ambient-open set satisfying the corrected region clause through a strip over a D1 disk.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S12Cover308

open scoped ContDiff
open KWEnergyStepC3S12Seam287 (Rp knotBall OmegaSet P_knot P_int P_end phi GlueAnalytic seamR seamR_nonneg
  seamR_pos)
open KWEnergyStepC3S11Lean245 (strip rBall diskD1 rootFree P_ordStar)
open KWEnergyStepC3S7Lean246 (rad clX CoverHyp S7 S7Concl)

/-- Corrected region clause (287 REVIEW item 1): read on `U ∩ spatialH`. -/
def RegionH (d : KWTargetApproximation.Data) (R h : ℝ) (dp : Fin 2 → ℝ) (dD : Set (ℝ × ℝ) → ℝ)
    (U : Set KWA3StaticSlices.SpatialPoint) : Prop :=
  (∃ p, U ∩ KWA3SliceCore.spatialH ⊆ knotBall d p (dp p)) ∨
    (∃ D, diskD1 d D ∧ U ∩ KWA3SliceCore.spatialH ⊆ strip D (dD D)) ∨
    U ∩ KWA3SliceCore.spatialH ⊆ OmegaSet R h

/-- Corrected cover clause: 246 `CoverHyp` (ambient-open `U j` covering `cl X ∩ {r ≤ 7R/4}`) and the
corrected region clause for every member. -/
def CoverH (d : KWTargetApproximation.Data) (R h : ℝ) (dp : Fin 2 → ℝ) (dD : Set (ℝ × ℝ) → ℝ) {N : ℕ}
    (U : Fin N → Set KWA3StaticSlices.SpatialPoint) : Prop :=
  CoverHyp R U ∧ ∀ j, RegionH d R h dp dD (U j)

/-- **Corrected named gluing Prop.** Same shape as 287 `PUCover` (Seam287.lean:97-107) with the region clause
replaced by `CoverH`. -/
def PUCoverH (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) : Prop :=
  ∀ (dp : Fin 2 → ℝ) (dD : Set (ℝ × ℝ) → ℝ), (∀ p, 0 < dp p) → (∀ D, 0 < dD D) →
    ∃ (h : ℝ) (N : ℕ) (U : Fin N → Set KWA3StaticSlices.SpatialPoint), 0 < h ∧ CoverH d R h dp dD U ∧
      ∀ (χinf : KWA3StaticSlices.SpatialPoint → ℝ) (χ : Fin N → KWA3StaticSlices.SpatialPoint → ℝ),
        ContDiff ℝ ∞ χinf → (∀ j, ContDiff ℝ ∞ (χ j)) →
        (∀ z ∈ clX, χinf z ^ 2 + ∑ j, χ j z ^ 2 = 1) →
        tsupport (KWEnergyStepC3S5Lean240.spatialGrad χinf) ⊆ KWE3RestrictK147Rev.KsetE R →
        (∀ j, tsupport (KWEnergyStepC3S5Lean240.spatialGrad (χ j)) ⊆ KWE3RestrictK147Rev.KsetE R) →
        GlueAnalytic d R hR χinf χ

/-- The planar disk of the C1 row: center `(0, 7R/4)`, radius `7R/8`. -/
def diskC1 (R : ℝ) : Set (ℝ × ℝ) :=
  setOf (fun x : ℝ × ℝ => (x.1 - (0 : ℝ)) ^ 2 + (x.2 - 7 * R / 4) ^ 2 < (7 * R / 8) ^ 2)

theorem diskC1_D1 (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 < R) : diskD1 d (diskC1 R) := by
  refine ⟨⟨?_, ?_⟩, ⟨((0 : ℝ), 7 * R / 4), 7 * R / 8, by positivity, rfl⟩⟩
  · refine (Metric.isBounded_closedBall (x := ((0 : ℝ), 7 * R / 4)) (r := 7 * R / 8)).subset ?_
    intro x hx
    have hx' : (x.1 - 0) ^ 2 + (x.2 - 7 * R / 4) ^ 2 < (7 * R / 8) ^ 2 := hx
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;>
      nlinarith [sq_nonneg (x.1 - 0), sq_nonneg (x.2 - 7 * R / 4), sq_nonneg (x.1 - 0 + 7 * R / 8),
        sq_nonneg (x.1 - 0 - 7 * R / 8), sq_nonneg (x.2 - 7 * R / 4 + 7 * R / 8),
        sq_nonneg (x.2 - 7 * R / 4 - 7 * R / 8)]
  · intro j hj
    have hsub : closure (diskC1 R) ⊆
        setOf (fun x : ℝ × ℝ => (x.1 - (0 : ℝ)) ^ 2 + (x.2 - 7 * R / 4) ^ 2 ≤ (7 * R / 8) ^ 2) :=
      closure_lt_subset_le (by fun_prop) continuous_const
    have h1 := hsub hj
    simp only [Set.mem_setOf_eq] at h1
    nlinarith [sq_nonneg (KWTargetApproximation.center d j - 0)]

/-- The open set of the C1 row: the ambient slab over `diskC1 R` below height 1 (contains boundary points). -/
def slabC1 (R : ℝ) : Set KWA3StaticSlices.SpatialPoint :=
  setOf (fun z : KWA3StaticSlices.SpatialPoint => (z 0, z 1) ∈ diskC1 R ∧ z 2 < 1)

theorem slabC1_open (R : ℝ) : IsOpen (slabC1 R) :=
  (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (continuous_apply 2) continuous_const)

/-- **C1 (non-refutation row).**  The 287 R1 witness point `(0, 7R/4, 0)`, with the R1 radii
`dp = 7R/4`, `dD = 1`, lies in an ambient-open set obeying the corrected region clause (strip disjunct), so the
`pucover_false` point argument does not transfer to `CoverH`. -/
theorem c1_point_region (d : KWTargetApproximation.Data) (R h : ℝ) (hR : 0 < R) :
    ∃ U : Set KWA3StaticSlices.SpatialPoint, IsOpen U ∧
      (![0, 7 * R / 4, 0] : KWA3StaticSlices.SpatialPoint) ∈ U ∧
      (![0, 7 * R / 4, 0] : KWA3StaticSlices.SpatialPoint) ∈ clX ∧
      rad (![0, 7 * R / 4, 0] : KWA3StaticSlices.SpatialPoint) ≤ 7 * R / 4 ∧
      RegionH d R h (fun _ => 7 * R / 4) (fun _ => 1) U := by
  refine ⟨slabC1 R, slabC1_open R, ?_, ?_, ?_, Or.inr (Or.inl ⟨diskC1 R, diskC1_D1 d R hR, ?_⟩)⟩
  · show ((![0, 7 * R / 4, 0] : KWA3StaticSlices.SpatialPoint) 0,
        (![0, 7 * R / 4, 0] : KWA3StaticSlices.SpatialPoint) 1) ∈ diskC1 R ∧
      (![0, 7 * R / 4, 0] : KWA3StaticSlices.SpatialPoint) 2 < 1
    simp only [diskC1, Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    constructor
    · nlinarith
    · norm_num
  · show (0 : ℝ) ≤ (![0, 7 * R / 4, 0] : KWA3StaticSlices.SpatialPoint) 2
    simp
  · show Real.sqrt (((![0, 7 * R / 4, 0] : KWA3StaticSlices.SpatialPoint) 0) ^ 2 +
      ((![0, 7 * R / 4, 0] : KWA3StaticSlices.SpatialPoint) 1) ^ 2 +
      ((![0, 7 * R / 4, 0] : KWA3StaticSlices.SpatialPoint) 2) ^ 2) ≤ 7 * R / 4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]
    rw [show (0 : ℝ) ^ 2 + (7 * R / 4) ^ 2 + 0 ^ 2 = (7 * R / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  · rintro z ⟨⟨hD, h1⟩, hH⟩
    exact ⟨hD, hH, h1⟩

end KWEnergyStepC3S12Cover308
