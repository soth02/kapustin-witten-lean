import CCellAverage
import CIntervalPoincare

/-! # Coordinate-0 lift of the 1D deviation estimate to the literal 3D box

Dispatch 003 primary target.  For the project's `box a b = univ.pi (Ico (a j) (b j))`
and the project's `spatialCoordDeriv`, we lift `KWCIntervalPoincare.interval_cell_average`
from one interval to coordinate `0` of the three-dimensional box.

Nothing here proves `KWCCellAverage.BoxCellAverageBound`: that needs all three
coordinates and the telescoping argument.  This is one coordinate only.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace KWCCoordAverage

open MeasureTheory Set Function Filter
open KWCBoxGrid KWCCellAverage KWA3StaticSlices
open scoped ContDiff ENNReal Topology

/-- The coordinate-`0` average of `f` over the box's `0`-edge, at the remaining
coordinates of `z`.  Division by the actual side length `b 0 - a 0` is part of
the definition; the control file exhibits the failure of the unnormalised form. -/
def coordAverage (f : SpatialPoint → ℝ) (a b : SpatialPoint) (z : SpatialPoint) : ℝ :=
  (b 0 - a 0)⁻¹ * ∫ t in Ico (a 0) (b 0), f (update z 0 t)

/-- `coordAverage` does not depend on the coordinate being averaged. -/
theorem coordAverage_update (f : SpatialPoint → ℝ) (a b : SpatialPoint)
    (z : SpatialPoint) (t : ℝ) :
    coordAverage f a b (update z 0 t) = coordAverage f a b z := by
  unfold coordAverage
  simp [update_idem]

/-- Averaging a constant returns that constant, on a nondegenerate edge. -/
theorem coordAverage_const (c : ℝ) (a b : SpatialPoint) (z : SpatialPoint)
    (h : a 0 < b 0) :
    coordAverage (fun _ => c) a b z = c := by
  have hL : (0:ℝ) < b 0 - a 0 := by linarith
  unfold coordAverage
  simp only [setIntegral_const, Real.volume_Ico, smul_eq_mul,
    ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ b 0 - a 0)]
  field_simp

/-- The section of `f` in coordinate `0` through `z`. -/
def edgeSection (f : SpatialPoint → ℝ) (z : SpatialPoint) : ℝ → ℝ :=
  fun s => f (update z 0 s)

/-- The ordinary derivative of the section is the project's coordinate derivative
at the corresponding point.  This is the bridge demanded by the dispatch: no
averaged function is differentiated. -/
theorem deriv_section0 (f : SpatialPoint → ℝ) (z : SpatialPoint) (t : ℝ) :
    deriv (edgeSection f z) t = spatialCoordDeriv f (update z 0 t) 0 := by
  unfold edgeSection spatialCoordDeriv
  simp [update_idem]

/-- Smoothness of the section, inherited from global smoothness of `f`. -/
theorem contDiff_edgeSection {f : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (z : SpatialPoint) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (edgeSection f z) := by
  unfold edgeSection
  exact hf.comp (contDiff_update _ z 0)

/-- **Section estimate.**  For each fixed `z`, the 1D deviation bound applies to
the section of the original `f`, with the project's coordinate derivative on the
right-hand side. -/
theorem edgeSection_estimate {f : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (a b : SpatialPoint) (z : SpatialPoint)
    (h : a 0 < b 0) :
    (∫ t in Ico (a 0) (b 0), (f (update z 0 t) - coordAverage f a b z) ^ 2)
      ≤ (b 0 - a 0) ^ 2 *
        ∫ t in Ico (a 0) (b 0), (spatialCoordDeriv f (update z 0 t) 0) ^ 2 := by
  have key := KWCIntervalPoincare.interval_cell_average (edgeSection f z)
      (contDiff_edgeSection hf z) h
  have hAvg : coordAverage f a b z
      = (b 0 - a 0)⁻¹ * ∫ y in Ico (a 0) (b 0), edgeSection f z y := rfl
  calc (∫ t in Ico (a 0) (b 0), (f (update z 0 t) - coordAverage f a b z) ^ 2)
      = ∫ t in Ico (a 0) (b 0),
          (edgeSection f z t - (b 0 - a 0)⁻¹ * ∫ y in Ico (a 0) (b 0), edgeSection f z y) ^ 2 := by
        rw [hAvg]; rfl
    _ ≤ (b 0 - a 0) ^ 2 * ∫ t in Ico (a 0) (b 0), (deriv (edgeSection f z) t) ^ 2 := key
    _ = (b 0 - a 0) ^ 2 *
          ∫ t in Ico (a 0) (b 0), (spatialCoordDeriv f (update z 0 t) 0) ^ 2 := by
        congr 1
        exact setIntegral_congr_fun measurableSet_Ico
          (fun t _ => by rw [deriv_section0])

end KWCCoordAverage
