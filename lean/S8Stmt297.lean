import S7Stmt246
import Split228

/-!
# Job energy-stepc3-s8-lean-297 (ENERGY-STEPC3-S8-Lean): statement of StepC3 leaf S8 (084 E)

232 PROOF.md:25 (S8 row, accepted as written by 232 REVIEW (b)):
`∀ d, ValidData d → ScalarData d → ∃ R_0 C_E, ∀ R ≥ R_0, ∀ v hv, tsupport v ⊆ {r > R} →
 ‖coreElement v hv‖ ≤ C_E‖toLp (Hpt d v)‖`.

Conventions (as 246 / 239 D1): `tsupport v` is `tsupport (KWA3SliceCore.sliceValue v)`; `r` is the 246 `rad`
(the Euclidean radius inside `KWE3RestrictK147Rev.KsetE`); `toLp` needs the `MemLp` witness, exactly as in
`KWEnergyCoreTLean228.StepC3` (Split228.lean:26-31).  `R_0` is existential and exported (239 D3).
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S8Lean297

/-- The far region `{r > R}` of the S8 row. -/
def farSet (R : ℝ) : Set KWA3StaticSlices.SpatialPoint := {z | R < KWEnergyStepC3S7Lean246.rad z}

/-- S8 conclusion at a fixed radius `R0` and constant `CE` (C_E independent of R: it is chosen before `∀ R`). -/
def S8Concl (d : KWTargetApproximation.Data) (R0 CE : ℝ) : Prop :=
  ∀ R : ℝ, R0 ≤ R → ∀ (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hm : MeasureTheory.MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure),
    tsupport (KWA3SliceCore.sliceValue v) ⊆ farSet R →
      ‖KWE3JetCarrier121.coreElement v hv‖ ≤ CE * ‖hm.toLp (KWE3HExt146.Hpt d v)‖

/-- S8 at the radius `R0` (the object the S12 seam binds, 239 D3). -/
def S8At (d : KWTargetApproximation.Data) (R0 : ℝ) : Prop := ∃ CE : ℝ, S8Concl d R0 CE

/-- **S8 (guarded, 232 row, R_0 existential).** -/
def S8 : Prop :=
  ∀ d : KWTargetApproximation.Data, KWTargetApproximation.ValidData d → KWMinimumTarget.ScalarData d →
    ∃ R0 : ℝ, S8At d R0

end KWEnergyStepC3S8Lean297
