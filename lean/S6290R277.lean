import Mathlib.MeasureTheory.Measure.SeparableMeasure
import S1278
import C1Kernel278R277
import Seamm272

/-! Job 290: 244 S6 in Lean. `SeparableSpace (Carrier μX)` (= `SeparableSpace (Lp CValue 2 μX)`, by
`abbrev`) from `[CountablyGenerated X] [SFinite μX]`, via the pinned Mathlib instances
`IsSeparable` (SeparableMeasure.lean:378) and `Lp.SecondCountableTopology` (:423), built into the
owned overlay `build/mlov6`. At the concrete `KWSeamm280.muX := volume.restrict {q | 0 < q 2}` on
`Fin 3 → ℝ` both binders are discharged, so `CoordUnitary (Carrier muX)` (S1278) and the
`PlanVVKernel` conjunct (`KWS1278C1.c1_kernel_hK_free`) follow with only `hC : PlanVV ℂ` left. -/

set_option autoImplicit false

open MeasureTheory

namespace KWS6290

/-- The exponent side condition of `Lp.SecondCountableTopology` at `p = 2`. -/
theorem fact_two_ne_top : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

/-- `Carrier μX` is literally `Lp CValue 2 μX` (the card's "=" is definitional). -/
theorem carrier_eq {X : Type*} [MeasurableSpace X] (μX : Measure X) :
    KWSzaHtail258.Carrier μX = Lp KWSzaHtail258.CValue 2 μX := rfl

/-- (b) as named binders, outcome (i-) shape: separability of the carrier. An `instance`, because
`PlanVVKernel K U` itself takes `[SeparableSpace K]` (D7251.lean:40-41), so the consumer statement
only elaborates once the instance is in scope. -/
instance separableSpace_carrier {X : Type*} [MeasurableSpace X] (μX : Measure X)
    [MeasurableSpace.CountablyGenerated X] [SFinite μX] :
    TopologicalSpace.SeparableSpace (KWSzaHtail258.Carrier μX) := by
  haveI := fact_two_ne_top
  infer_instance

/-- (b) as named binders: the S1278 coordinate unitary on the carrier. -/
theorem coordUnitary_carrier {X : Type*} [MeasurableSpace X] (μX : Measure X)
    [MeasurableSpace.CountablyGenerated X] [SFinite μX] :
    KWPlanVV267.CoordUnitary (KWSzaHtail258.Carrier μX) :=
  KWS1278.coordUnitary_of_separable _

/-- (b) as named binders at the literal consumer `c1_kernel_exists` (via `c1_kernel_hK_free`). -/
theorem c1_kernel_of_cg_sfinite {X : Type*} [MeasurableSpace X] (μX : Measure X)
    [MeasurableSpace.CountablyGenerated X] [SFinite μX] (hC : KWSzaD7251.PlanVV ℂ) :
    ∃ U, KWSzaD7251.PlanVVKernel (KWSzaHtail258.Carrier μX) U :=
  KWS1278C1.c1_kernel_hK_free μX hC

/-- (a) at the actual `X3 = Fin 3 → ℝ` of 262/280: the Borel σ-algebra is countably generated. -/
theorem countablyGenerated_X3 : MeasurableSpace.CountablyGenerated KWSeamm280.X3 := inferInstance

/-- (a) at the actual `muX` of 262/280: s-finite (it is σ-finite, `KWSeamm280.muX_sigmaFinite`). -/
theorem sFinite_muX : SFinite KWSeamm280.muX := inferInstance

/-- (i) at `muX`: 244 S6 in Lean (an `instance` for the same reason as `separableSpace_carrier`). -/
instance separableSpace_carrier_muX :
    TopologicalSpace.SeparableSpace (KWSzaHtail258.Carrier KWSeamm280.muX) :=
  haveI := countablyGenerated_X3
  haveI := sFinite_muX
  separableSpace_carrier KWSeamm280.muX

/-- (i) at `muX`: `CoordUnitary (Carrier muX)`, the S1278 conclusion with no binder left. -/
theorem coordUnitary_carrier_muX : KWPlanVV267.CoordUnitary (KWSzaHtail258.Carrier KWSeamm280.muX) :=
  KWS1278.coordUnitary_of_separable _

/-- (i) at `muX`, consumer form: the PlanVVKernel conjunct of hseamE with only `hC` remaining. -/
theorem c1_kernel_muX (hC : KWSzaD7251.PlanVV ℂ) :
    ∃ U, KWSzaD7251.PlanVVKernel (KWSzaHtail258.Carrier KWSeamm280.muX) U :=
  KWS1278C1.c1_kernel_hK_free KWSeamm280.muX hC

end KWS6290
