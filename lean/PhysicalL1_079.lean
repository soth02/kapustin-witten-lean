/-
Packet 079, lane A: the ACTUAL physical L1 supplier.

Two statements, both about the literal `KWDeriv075.E075` density of an actual core
slice sampled at one positive radius:

* `integrable_E075_079` -- `E075 v r` is `σplus`-integrable.  This is DERIVED from the
  accepted actual `L2` representatives (review-022 `integrable_core_bFiber_sq` and
  review-021 `integrable_core_value_bFiber_right`), transported pointwise through the
  accepted review-022 `fiber_energy_expand` and review-042 `inner_block_actual`.
  No new compact-support/Hardy domination is introduced, and the cross term
  `⟪Γ W, x⟫` is retained, never dropped.
* `core_Q_eq_integral_E075_079` -- the actual angular energy at the core point is the
  `σplus` integral of that same density.  This is the accepted review-043 `core_form043`
  read through the frozen 075 definitions `E075`/`W075`; no sign, offset or norm is
  changed.

Nothing here is assumed: both theorems take only `SliceCore v` and `0 < r`.
-/
import DerivativeInterface075
import PositivityInterface043

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWLaneA079

open MeasureTheory Measure Metric Set
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- **Lane A, target 2.**  The accepted signed core form of review 043, stated with the
frozen 075 density `E075`.  `E075 = ‖W075‖² + ⟪Γ(ω) W075, value⟫` and
`W075 = S + R042` are the literal 075 definitions, so this is exactly `core_form043`. -/
theorem core_Q_eq_integral_E075_079 {v : SliceCorrection} (hv : SliceCore v)
    {r : ℝ} (hr : 0 < r) :
    KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hv hr)
      = ∫ w : sphere (0 : E3) 1, KWDeriv075.E075 v r w ∂σplus := by
  rw [KWPositivity043.core_form043 hv hr]
  simp only [KWDeriv075.E075, KWDeriv075.W075]

/-- **Lane A, target 1.**  `E075 v r` is `σplus`-integrable for every actual core slice
at every positive radius.  Both summands come from the actual `L2` representatives of
`B` and `J` at the core point; the pointwise identification uses only the accepted
`fiber_energy_expand` (Γ-isometry) and `inner_block_actual` (tangential+potential block). -/
theorem integrable_E075_079 {v : SliceCorrection} (hv : SliceCore v)
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun w : sphere (0 : E3) 1 => KWDeriv075.E075 v r w) σplus := by
  have h1 : Integrable (fun u : sphere (0 : E3) 1 =>
      ‖KWAngularOperator.bFiber (u : E3) (KWValueCarrier.valueOutput v r u)
          (angularOutput v r u)‖ ^ 2) σplus :=
    KWAngularCoreEnergy.integrable_core_bFiber_sq hv hr
  have h2 : Integrable (fun u : sphere (0 : E3) 1 =>
      @inner ℝ _ _ (KWValueCarrier.valueOutput v r u)
        (KWAngularOperator.bFiber (u : E3) (KWValueCarrier.valueOutput v r u)
          (angularOutput v r u))) σplus :=
    KWAngularCoreSymmetry.integrable_core_value_bFiber_right hv hv hr hr
  have hpt : ∀ u : sphere (0 : E3) 1,
      ‖KWAngularOperator.bFiber (u : E3) (KWValueCarrier.valueOutput v r u)
          (angularOutput v r u)‖ ^ 2
        + @inner ℝ _ _ (KWValueCarrier.valueOutput v r u)
            (KWAngularOperator.bFiber (u : E3) (KWValueCarrier.valueOutput v r u)
              (angularOutput v r u))
      = KWDeriv075.E075 v r u := by
    intro u
    rw [KWAngularCoreEnergy.fiber_energy_expand u (KWValueCarrier.valueOutput v r u)
      (angularOutput v r u), KWFull042.inner_block_actual v r u]
    simp only [KWDeriv075.E075, KWDeriv075.W075]
  exact (h1.add h2).congr (Filter.Eventually.of_forall hpt)

end KWLaneA079

#print axioms KWLaneA079.core_Q_eq_integral_E075_079
#print axioms KWLaneA079.integrable_E075_079
