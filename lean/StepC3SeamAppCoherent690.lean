import Glue156
import Main314J
import Application531
import S11Star245
import S8GuardedEndRegionOriginalMW43681
import S10Knot298
import Seam287
import S8Stmt297

/-! ENERGY-STEPC3-SEAMAPP-COHERENT-ENV-REBUILD-690-Lean: the accepted seam `KWGlueHpt156.seamG` applied to the
accepted knot (314, rebuilt rename-only as `Main314J` on the coherent 014 + `MainHN678` environment),
ordinary-region (245 + 531) and end (683) suppliers, with `P_int` the one explicit hypothesis.
Adapters B2 (delta) and B3 (constant normalization `max CE 0`) of RECONCILIATION 687. No new mathematics. -/

set_option autoImplicit false

namespace KWStepC3SeamAppCoherent690

/-- B2: the S10 (298) and seam (287) `P_knot` bodies agree up to delta of their own `knotBall`/`Rp`. -/
theorem pKnot_287_of_298 (d : KWTargetApproximation.Data)
    (h : KWEnergyStepC3S10Lean298.P_knot d) : KWEnergyStepC3S12Seam287.P_knot d := h

/-- B3: S8 at `R0` with constant `CE` gives the seam's `P_end` with the nonnegative constant `max CE 0`. -/
theorem pEnd_of_S8At (d : KWTargetApproximation.Data) {R0 : ℝ}
    (h : KWEnergyStepC3S8Lean297.S8At d R0) : KWEnergyStepC3S12Seam287.P_end d R0 := by
  obtain ⟨CE, hCE⟩ := h
  exact ⟨max CE 0, le_max_right _ _, fun R hR v hv hm hsupp =>
    (hCE R hR v hv hm hsupp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

/-- C: Step C3 from the accepted seam, with `P_int` at every seam radius as the one explicit hypothesis. -/
theorem stepC3_of_pInt (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d)
    (hI : ∀ R0 : ℝ, KWEnergyStepC3S12Seam287.P_int d (KWEnergyStepC3S12Seam287.seamR d R0)
      (KWEnergyStepC3S12Seam287.seamR_nonneg d hd R0)) :
    ∃ R : ℝ, ∃ hR : 0 ≤ R, KWEnergyCoreTLean228.StepC3 d R hR := by
  obtain ⟨R0, hS8⟩ := S8GuardedEndRegionOriginalMW43681.s8_guarded_end_region d hd hs
  exact KWGlueHpt156.seamG d hd hs R0 (pKnot_287_of_298 d (KWF405Join314.literal_consumer d hd hs))
    (KWEnergyStepC3S11Lean245.P_ordStar_of_AO d hd hs (KWGT231Repair531.aotyped_consumer d hs) _ _)
    (hI R0) (pEnd_of_S8At d hS8)

end KWStepC3SeamAppCoherent690
