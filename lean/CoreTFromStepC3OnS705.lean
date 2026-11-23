import StepC3Compose700
import Split228
import Peetre217
import Seam217

/-! ENERGY-CORET-TH088-ON-S-FROM-STEPC3-704-705-Lean (re-plan of 701 on the accepted Step C3 path S, rule 52):
the core estimate `CoreT` (the `hT` premise of `KWEnergyPeetreE3Lean217.h088_of_hRK_hT` at `ρ := R`) for every
datum with `ValidData` and `ScalarData`, from Step C3 readmitted on S (`KWStepC3Compose700.stepC3_of_scalarData`,
review 704). The proofs are 701's (`src/CoreTOnP.lean`, pinned) under the new names; of 228 only the definition
`StepC3` is used. No HRK here. -/

set_option autoImplicit false

noncomputable section

namespace KWCoreTFromStepC3OnS705

/-- On the core, `Hact` is the L² class of the pointwise `Hpt d v` (146 `H_ext` row 1 via 217 `Hact_eq_choose`). -/
theorem stepHact_onS (d : KWTargetApproximation.Data) (C : ℝ)
    (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C)
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hm : MeasureTheory.MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure) :
    KWCoreLowerBoundTyped161.Hact d C hB (KWE3JetCarrier121.coreElement v hv) =
      hm.toLp (KWE3HExt146.Hpt d v) := by
  rw [KWEnergyPeetreE3Lean217.Hact_eq_choose]
  apply MeasureTheory.Lp.ext
  exact ((Classical.choose_spec (KWE3HExt146.H_ext d C hB)).1 v hv).trans hm.coeFn_toLp.symm

/-- `StepC3 d R hR` gives the literal `hT` at `ρ := R`, for every `(C, hB)` with the same `K`. -/
theorem hT_of_C3_onS (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R)
    (hC3 : KWEnergyCoreTLean228.StepC3 d R hR) :
    ∀ (C : ℝ) (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      ∃ K : ℝ, KWEnergyPeetreE3Lean217.CoreT d C hB R hR K := by
  intro C hB
  obtain ⟨K, hK⟩ := hC3
  refine ⟨K, fun v hv => ?_⟩
  obtain ⟨hm, -⟩ := hB.2 v hv
  rw [stepHact_onS d C hB v hv hm]
  exact hK v hv hm

/-- `CoreT` for every datum with `ValidData d` and `ScalarData d`, at the radius `R` of Step C3 on S (review 704). -/
theorem coreT_of_scalarData : ∀ (d : KWTargetApproximation.Data), KWTargetApproximation.ValidData d →
    KWMinimumTarget.ScalarData d → ∃ R : ℝ, ∃ hR : 0 ≤ R,
      ∀ (C : ℝ) (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
        ∃ K : ℝ, KWEnergyPeetreE3Lean217.CoreT d C hB R hR K := by
  intro d hd hs
  obtain ⟨R, hR, hC3⟩ := KWStepC3Compose700.stepC3_of_scalarData d hd hs
  exact ⟨R, hR, hT_of_C3_onS d R hR hC3⟩

end KWCoreTFromStepC3OnS705
