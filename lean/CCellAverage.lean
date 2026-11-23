import CCellProjection
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Cell averages and the one remaining analytic inequality

This file isolates the **only** unproved analytic input of the interior
compactness argument, in a form that mentions no operator, no carrier and no
compactness: an elementary Poincaré-type bound for a **smooth compactly
supported real function on an axis-parallel box**.

`BoxCellAverageBound` says: on a half-open box whose sides are all at most
`h`, the `L²` deviation of `f` from its average over that box is controlled by
`3 h²` times the `L²` norm of the three coordinate derivatives **over the same
box**.  Both the gradient factor and the side-length factor are part of the
statement; the control file exhibits the exact failure of the version with the
gradient term deleted.

The vector-valued consequence `vec_bound` (24 slots at once) is derived here,
so that the reduction file only has to feed the actual reconstructed field in.
-/

noncomputable section
set_option maxHeartbeats 1000000
namespace KWCCellAverage

open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWCSliceJets
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCPhysicalSlice KWCBoxGrid
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

/-! ## Averages over a box -/

/-- The product of the side lengths of a box. -/
def boxVol (a b : SpatialPoint) : ℝ := ∏ j, (b j - a j)

theorem boxVol_eq_volume {a b : SpatialPoint} (h : ∀ j, a j ≤ b j) :
    boxVol a b = (volume (box a b)).toReal := (volume_box_toReal h).symm

theorem boxVol_pos {a b : SpatialPoint} (h : ∀ j, a j < b j) : 0 < boxVol a b :=
  Finset.prod_pos fun j _ => sub_pos.mpr (h j)

/-- The average of a scalar field over a half-open box. -/
def boxAverage (f : SpatialPoint → ℝ) (a b : SpatialPoint) : ℝ :=
  (boxVol a b)⁻¹ * ∫ z in box a b, f z

/-- The average of a 24-component physical field over a half-open box. -/
def vecBoxAverage (F : SpatialPoint → PhysicalValue) (a b : SpatialPoint) : PhysicalValue :=
  (boxVol a b)⁻¹ • ∫ z in box a b, F z

theorem vecBoxAverage_apply {F : SpatialPoint → PhysicalValue} {a b : SpatialPoint}
    (hF : IntegrableOn F (box a b) volume) (i : Slot) :
    vecBoxAverage F a b i = boxAverage (fun z => F z i) a b := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hF
  simp only [vecBoxAverage, boxAverage, PiLp.smul_apply, smul_eq_mul]
  congr 1
  simpa using h.symm

/-- The Euclidean norm of a physical value, squared. -/
theorem physicalValue_norm_sq (w : PhysicalValue) : ‖w‖ ^ 2 = ∑ i : Slot, (w i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

/-! ## The residual analytic obligation -/

/-- **THE ONE REMAINING ANALYTIC INPUT.**  For a smooth compactly supported
real function on `ℝ³` and any axis-parallel half-open box with all sides at
most `h`, the squared `L²` deviation from the box average is at most `3 h²`
times the squared `L²` norm of the coordinate derivatives on that box.

This is the elementary Poincaré / cell-average inequality.  It contains **no**
operator-theoretic content: no carrier, no `Lp` space, no compactness.  It is
stated here and consumed in `CInteriorRellich`; it is *not* proved in this
lane. -/
def BoxCellAverageBound : Prop :=
  ∀ (f : SpatialPoint → ℝ), ContDiff ℝ (∞ : WithTop ℕ∞) f → HasCompactSupport f →
  ∀ (a b : SpatialPoint) (h : ℝ), (∀ j, a j < b j) → (∀ j, b j - a j ≤ h) →
    (∫ z in box a b, (f z - boxAverage f a b) ^ 2)
      ≤ 3 * h ^ 2 * ∑ j : Fin 3, ∫ z in box a b, (spatialCoordDeriv f z j) ^ 2

/-! ## The 24-slot consequence -/

theorem integrableOn_box_of_continuous {g : SpatialPoint → ℝ} (hg : Continuous g)
    (a b : SpatialPoint) : IntegrableOn g (box a b) volume :=
  (hg.locallyIntegrable.integrableOn_isCompact (by
    rw [closedBox]; exact isCompact_univ_pi fun j => isCompact_Icc)).mono_set
    (box_subset_closedBox a b)

theorem integrableOn_box_of_continuous_vec {F : SpatialPoint → PhysicalValue}
    (hF : Continuous F) (a b : SpatialPoint) : IntegrableOn F (box a b) volume :=
  (hF.locallyIntegrable.integrableOn_isCompact (by
    rw [closedBox]; exact isCompact_univ_pi fun j => isCompact_Icc)).mono_set
    (box_subset_closedBox a b)

/-- **The 24-slot cell-average inequality**, derived from the scalar one by
expanding the Euclidean norm slot by slot. -/
theorem vec_bound (H : BoxCellAverageBound) (F : SpatialPoint → PhysicalValue)
    (hcont : Continuous F) (hsm : ∀ i : Slot, ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => F z i))
    (hcs : ∀ i : Slot, HasCompactSupport (fun z => F z i))
    (a b : SpatialPoint) (h : ℝ) (hab : ∀ j, a j < b j) (hle : ∀ j, b j - a j ≤ h) :
    (∫ z in box a b, ‖F z - vecBoxAverage F a b‖ ^ 2)
      ≤ 3 * h ^ 2 * ∑ i : Slot, ∑ j : Fin 3,
          ∫ z in box a b, (spatialCoordDeriv (fun q => F q i) z j) ^ 2 := by
  have hFint : IntegrableOn F (box a b) volume := integrableOn_box_of_continuous_vec hcont a b
  have hpt : ∀ z, ‖F z - vecBoxAverage F a b‖ ^ 2 =
      ∑ i : Slot, (F z i - boxAverage (fun q => F q i) a b) ^ 2 := by
    intro z
    rw [physicalValue_norm_sq]
    exact Finset.sum_congr rfl fun i _ => by
      rw [PiLp.sub_apply, vecBoxAverage_apply hFint i]
  have hintg : ∀ i : Slot,
      IntegrableOn (fun z => (F z i - boxAverage (fun q => F q i) a b) ^ 2) (box a b) volume := by
    intro i
    apply integrableOn_box_of_continuous
    exact (((hsm i).continuous).sub continuous_const).pow 2
  calc (∫ z in box a b, ‖F z - vecBoxAverage F a b‖ ^ 2)
      = ∫ z in box a b, ∑ i : Slot, (F z i - boxAverage (fun q => F q i) a b) ^ 2 := by
        exact integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∑ i : Slot, ∫ z in box a b, (F z i - boxAverage (fun q => F q i) a b) ^ 2 :=
        integral_finset_sum _ fun i _ => hintg i
    _ ≤ ∑ i : Slot, 3 * h ^ 2 * ∑ j : Fin 3,
          ∫ z in box a b, (spatialCoordDeriv (fun q => F q i) z j) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact H (fun z => F z i) (hsm i) (hcs i) a b h hab hle
    _ = 3 * h ^ 2 * ∑ i : Slot, ∑ j : Fin 3,
          ∫ z in box a b, (spatialCoordDeriv (fun q => F q i) z j) ^ 2 := by
        rw [Finset.mul_sum]

end KWCCellAverage

#print axioms KWCCellAverage.vecBoxAverage_apply
#print axioms KWCCellAverage.physicalValue_norm_sq
#print axioms KWCCellAverage.vec_bound
