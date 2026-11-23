import CBoxFubini

/-! # Coordinate-0 deviation estimate on the literal 3D box

Assembles `KWCCoordAverage.edgeSection_estimate` over the remaining two
coordinates using `KWCBoxFubini.integral_box_eq`.

The two integrability hypotheses are stated explicitly rather than derived;
deriving them from smoothness of `f` on a bounded box is the remaining step
recorded in RESULT.  They are hypotheses *of this lemma*, not new axioms.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace KWCCoord0Box

open MeasureTheory Set Function Filter
open KWCBoxGrid KWCCellAverage KWA3StaticSlices KWCCoordAverage KWCBoxFubini
open scoped ContDiff ENNReal Topology

/-- Re-inserting coordinate `0` is the same as updating it. -/
theorem update_insert0 (t s : ℝ) (y : Fin 2 → ℝ) :
    update (insert0 s y) 0 t = insert0 t y := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp
  · simp [Function.update_noteq (Fin.succ_ne_zero k)]

/-- The coordinate-0 average is constant along the coordinate being averaged. -/
theorem coordAverage_insert0 (f : SpatialPoint → ℝ) (a b : SpatialPoint)
    (t s : ℝ) (y : Fin 2 → ℝ) :
    coordAverage f a b (insert0 t y) = coordAverage f a b (insert0 s y) := by
  rw [← update_insert0 t s y, coordAverage_update]

/-- **Section estimate, in the iterated-integral coordinates.**  This is the
inequality integrated over the remaining two coordinates below. -/
theorem section_estimate_at {f : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (a b : SpatialPoint) (h0 : a 0 < b 0)
    (y : Fin 2 → ℝ) :
    (∫ t, (f (insert0 t y) - coordAverage f a b (insert0 t y)) ^ 2 ∂(edgeMeasure a b 0))
      ≤ (b 0 - a 0) ^ 2 *
        ∫ t, (spatialCoordDeriv f (insert0 t y) 0) ^ 2 ∂(edgeMeasure a b 0) := by
  have key := edgeSection_estimate hf a b (insert0 (a 0) y) h0
  calc (∫ t, (f (insert0 t y) - coordAverage f a b (insert0 t y)) ^ 2 ∂(edgeMeasure a b 0))
      = ∫ t in Ico (a 0) (b 0),
          (f (update (insert0 (a 0) y) 0 t) - coordAverage f a b (insert0 (a 0) y)) ^ 2 := by
        unfold edgeMeasure
        exact setIntegral_congr_fun measurableSet_Ico (fun t _ => by
          rw [update_insert0, coordAverage_insert0 f a b t (a 0) y])
    _ ≤ (b 0 - a 0) ^ 2 * ∫ t in Ico (a 0) (b 0),
          (spatialCoordDeriv f (update (insert0 (a 0) y) 0 t) 0) ^ 2 := key
    _ = (b 0 - a 0) ^ 2 *
          ∫ t, (spatialCoordDeriv f (insert0 t y) 0) ^ 2 ∂(edgeMeasure a b 0) := by
        unfold edgeMeasure
        congr 1
        exact setIntegral_congr_fun measurableSet_Ico (fun t _ => by rw [update_insert0])

/-- **Primary target (coordinate 0), box form.**  Integrability of the two box
integrands, and of the iterated right-hand side, are explicit hypotheses of this
lemma; deriving them from smoothness on a bounded box is the recorded next step. -/
theorem coord0_box_estimate {f : SpatialPoint → ℝ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (a b : SpatialPoint)
    (hab : ∀ j, a j < b j)
    (hIntL : Integrable (fun z => (f z - coordAverage f a b z) ^ 2)
      (Measure.pi (edgeMeasure a b)))
    (hIntR : Integrable (fun z => (spatialCoordDeriv f z 0) ^ 2)
      (Measure.pi (edgeMeasure a b)))
    (hIntIter : Integrable (fun y => (b 0 - a 0) ^ 2 *
        ∫ t, (spatialCoordDeriv f (insert0 t y) 0) ^ 2 ∂(edgeMeasure a b 0))
      (restMeasure a b)) :
    (∫ z in box a b, (f z - coordAverage f a b z) ^ 2)
      ≤ (b 0 - a 0) ^ 2 * ∫ z in box a b, (spatialCoordDeriv f z 0) ^ 2 := by
  have h0 : a 0 < b 0 := hab 0
  rw [integral_box_eq a b _ hIntL, integral_box_eq a b _ hIntR,
      ← integral_const_mul]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun y => integral_nonneg (fun t => sq_nonneg _)))
    hIntIter
    (Filter.Eventually.of_forall (fun y => section_estimate_at hf a b h0 y))

end KWCCoord0Box
